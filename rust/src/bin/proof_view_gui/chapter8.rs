use std::sync::{Arc, OnceLock};
use super::*;

const PAIR_SOURCE: &str = "verification/mathlib/PhysicsFieldPairComparison.lean";
const PAIR_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsFieldPairComparison.lean");
const CUSTOM_NS: &str = "SignalY.ProofView.CustomFieldPair";
const CUSTOM_MARKER: &str = "\"SY_CH8_CUSTOM_FIELD_PAIR_OK\"";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rational(i64, i64);
impl Rational {
    fn normalized(n: i64, d: i64) -> Self {
        let (mut a, mut b) = (n.abs(), d);
        while b != 0 { (a,b) = (b,a%b); }
        Self(n/a,d/a)
    }
    fn parse(s: &str) -> Result<Self, String> {
        let (n,d)=s.split_once('/').unwrap_or((s,"1"));
        let n=n.parse::<i64>().map_err(|_| "Use exact integers or fractions.")?;
        let d=d.parse::<i64>().map_err(|_| "Use exact integers or fractions.")?;
        if !(-9999..=9999).contains(&n) || !(1..=9999).contains(&d) {
            return Err("Use numerator -9999..9999 and denominator 1..9999.".into());
        }
        Ok(Self::normalized(n,d))
    }
    fn sub(self, other: Self) -> Self {
        Self::normalized(self.0*other.1-other.0*self.1,self.1*other.1)
    }
    fn lean(self) -> String { format!("(({} : ℝ) / {})",self.0,self.1) }
    fn display(self) -> String {
        if self.1==1 { self.0.to_string() } else { format!("{}/{}", self.0,self.1) }
    }
}
type FieldRow = [Rational;5];
type FieldDelta = [Rational;4];
fn parse_field_row(row:&str) -> Result<FieldRow,String> {
    let values=row.split_ascii_whitespace().map(Rational::parse).collect::<Result<Vec<_>,_>>()?;
    values.try_into().map_err(|_| "Enter five numbers: value, d_t, d_x, d_y, d_z.".into())
}
fn field_delta(a:FieldRow,b:FieldRow) -> FieldDelta {
    std::array::from_fn(|i| b[i+1].sub(a[i+1]))
}
fn render_delta(d:FieldDelta) -> String {
    format!("({})",d.map(Rational::display).join(","))
}
fn field_vector(d: FieldDelta) -> String {
    format!("(fun j : Ix => if j = 0 then {} else if j = 1 then {} else if j = 2 then {} else {})",
        d[0].lean(),d[1].lean(),d[2].lean(),d[3].lean())
}
fn custom_field_source(a:FieldRow,b:FieldRow,d:FieldDelta) -> Result<String,String> {
    let text=PAIR_PIN.replace("\r\n","\n");
    let pair=text.strip_prefix("import PhysicsFieldConservation\n")
        .ok_or("Missing expected comparison import.")?;
    let da=field_vector(a[1..].try_into().unwrap());
    let db=field_vector(b[1..].try_into().unwrap());
    let diff=field_vector(d);
    let (la,lb)=(a[0].lean(),b[0].lean());
    Ok(format!(r#"{FC_SOURCE_PIN}
{pair}
namespace {CUSTOM_NS}
open PhysicsFieldConservation
theorem checked_pair (j : Ix) :
    divergence eta 0 (flatMetric.scaleBy {lb} {db}) j -
      divergence eta 0 (flatMetric.scaleBy {la} {da}) j = {diff} j := by
  rw [SignalY.PhysicsFieldPairComparison.flat_pair_any_gradients]
  fin_cases j <;> norm_num
end {CUSTOM_NS}
#print axioms {CUSTOM_NS}.checked_pair
#eval "SY_CH8_CUSTOM_FIELD_PAIR_OK"
"#))
}
fn live_custom_field(a:FieldRow,b:FieldRow) -> Result<FieldDelta,String> {
    let root=repo_root();
    let pins=|| {
        check_pin(root,FC_SOURCE,FC_SOURCE_PIN)?;
        check_pin(root,PAIR_SOURCE,PAIR_PIN)
    };
    pins()?;
    let d=field_delta(a,b);
    let source=custom_field_source(a,b,d)?;
    let mut child=Command::new("lake").args(["env","lean","--trust=0","--stdin"])
        .current_dir(root.join("verification/mathlib")).stdin(Stdio::piped())
        .stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e|e.to_string())?;
    let written=child.stdin.take().unwrap().write_all(source.as_bytes());
    let output=child.wait_with_output().map_err(|e|e.to_string())?;
    written.map_err(|e|e.to_string())?;
    let text=String::from_utf8_lossy(&output.stdout);
    let err=String::from_utf8_lossy(&output.stderr);
    if !output.status.success() || !err.trim().is_empty() {
        return Err(format!("Lean stopped: {} {}",text.trim(),err.trim()));
    }
    parse_reports(&text,CUSTOM_NS,CUSTOM_MARKER,&["checked_pair"])?;
    pins()?;
    Ok(d)
}
#[derive(Default)]
struct FieldEditor {
    rows:[String;2],
    selected:usize,
    open:bool,
    result:Option<Result<FieldDelta,String>>,
    worker:Option<Receiver<Result<FieldDelta,String>>>,
}
impl FieldEditor {
    fn submit(&mut self) {
        if self.worker.is_some() { return; }
        let input=parse_field_row(&self.rows[0]).and_then(|a| parse_field_row(&self.rows[1]).map(|b|(a,b)));
        self.result=None;
        match input {
            Ok((a,b)) => {
                let (tx,rx)=mpsc::channel();
                self.worker=Some(rx);
                thread::spawn(move || { let _=tx.send(live_custom_field(a,b)); });
            }
            Err(e) => self.result=Some(Err(e)),
        }
    }
    fn poll(&mut self) -> bool {
        if let Some(rx)=&self.worker {
            self.result=Some(match rx.try_recv() {
                Ok(r)=>r,
                Err(mpsc::TryRecvError::Empty)=>return false,
                Err(mpsc::TryRecvError::Disconnected)=>Err("Lean worker ended without a receipt.".into()),
            });
            self.worker=None;
            return true;
        }
        false
    }
}


const SOURCE: &str = "verification/mathlib/PhysicsRelationalKinematics.lean";
const INPUT: &str = "tools/proof-view/chapter8_relative.lean.inc";
const SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsRelationalKinematics.lean");
const INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_relative.lean.inc");
const ROT_SOURCE: &str = "verification/mathlib/PhysicsRotatingFrames.lean";
const ROT_INPUT: &str = "tools/proof-view/chapter8_rotating.lean.inc";
const ROT_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsRotatingFrames.lean");
const ROT_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_rotating.lean.inc");
const ROT_NS: &str = "SignalY.ProofView.Chapter8Rotating";
const ROT_MARKER: &str = "\"SY_CH8_ROTATING_LIVE_OK\"";
const ROT_CLAIMS: [&str; 6] = ["same_named_pair", "coordinate_velocity", "source_rate_zero",
    "length_sq_four", "two_directions", "length_does_not_select_direction"];
pub(super) const ROT_TITLE: &str = "SIGNAL Y / CHAPTER 8.2 / ROTATING FRAME";
const CLOCK_SOURCE: &str = "verification/mathlib/PhysicsProperTime.lean";
const CLOCK_INPUT: &str = "tools/proof-view/chapter8_clock.lean.inc";
const CLOCK_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsProperTime.lean");
const CLOCK_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_clock.lean.inc");
const CLOCK_NS: &str = "SignalY.ProofView.Chapter8Clock";
const CLOCK_MARKER: &str = "\"SY_CH8_CLOCK_LIVE_OK\"";
const CLOCK_CLAIMS: [&str; 5] = ["same_ordered_legs", "stationary_clock", "excursion_clock",
    "same_arrival_different_clocks", "both_clocks_survive_boost"];
const MOM_SOURCE: &str = "verification/mathlib/PhysicsTwoBodyMomentum.lean";
const MOM_INPUT: &str = "tools/proof-view/chapter8_momentum.lean.inc";
const MOM_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsTwoBodyMomentum.lean");
const MOM_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_momentum.lean.inc");
const MOM_NS: &str = "SignalY.ProofView.Chapter8Momentum";
const MOM_MARKER: &str = "\"SY_CH8_MOMENTUM_LIVE_OK\"";
const MOM_CLAIMS: [&str; 6] = ["exact_motion", "force_balance", "zero_momentum",
    "exact_frames", "center_and_recovery", "momentum_cannot_recover_gap"];
const EN_SOURCE: &str = "verification/mathlib/PhysicsTwoBodyEnergy.lean";
const EN_INPUT: &str = "tools/proof-view/chapter8_energy.lean.inc";
const EN_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsTwoBodyEnergy.lean");
const EN_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_energy.lean.inc");
const EN_NS: &str = "SignalY.ProofView.Chapter8Energy";
const EN_MARKER: &str = "\"SY_CH8_ENERGY_LIVE_OK\"";
const EN_CLAIMS: [&str; 6] = ["potential_split", "spatial_change_independent", "kinetic_path",
    "balance_rate", "energy_value", "exact_frames"];
const EQ_SOURCE: &str = "verification/mathlib/PhysicsRelativeEquilibrium.lean";
const EQ_INPUT: &str = "tools/proof-view/chapter8_equilibrium.lean.inc";
const EQ_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsRelativeEquilibrium.lean");
const EQ_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_equilibrium.lean.inc");
const EQ_NS: &str = "SignalY.ProofView.Chapter8Equilibrium";
const EQ_MARKER: &str = "\"SY_CH8_EQUILIBRIUM_LIVE_OK\"";
const EQ_CLAIMS: [&str; 5] = ["zero_field_unique", "unique_case_stays_fixed", "root_law_admits_both",
    "same_start_different_end", "checked_energy_does_not_freeze_the_previous_pair"];
const TQ_SOURCE: &str = "verification/mathlib/PhysicsAngularMomentum.lean";
const TQ_INPUT: &str = "tools/proof-view/chapter8_torque.lean.inc";
const TQ_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsAngularMomentum.lean");
const TQ_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_torque.lean.inc");
const TQ_NS: &str = "SignalY.ProofView.Chapter8Torque";
const TQ_MARKER: &str = "\"SY_CH8_TORQUE_LIVE_OK\"";
const TQ_CLAIMS: [&str; 6] = ["fixed_gap", "net_force_both", "parallel_torque_zero",
    "transverse_torque", "common_shift_preserves_torque", "net_force_cannot_recover_torque"];
const AR_SOURCE: &str = "verification/mathlib/PhysicsSweptArea.lean";
const AR_INPUT: &str = "tools/proof-view/chapter8_area.lean.inc";
const AR_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsSweptArea.lean");
const AR_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_area.lean.inc");
const AR_NS: &str = "SignalY.ProofView.Chapter8Area";
const AR_MARKER: &str = "\"SY_CH8_AREA_LIVE_OK\"";
const AR_CLAIMS: [&str; 6] = ["central_motion", "gap_turns", "held_angular", "rate",
    "equal_arcs", "chart_sign_reversed"];
const RD_SOURCE: &str = "verification/mathlib/PhysicsRadialPotential.lean";
const RD_INPUT: &str = "tools/proof-view/chapter8_radial.lean.inc";
const RD_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsRadialPotential.lean");
const RD_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_radial.lean.inc");
const RD_NS: &str = "SignalY.ProofView.Chapter8Radial";
const RD_MARKER: &str = "\"SY_CH8_RADIAL_LIVE_OK\"";
const RD_CLAIMS: [&str; 6] = ["unit_radius", "quadratic_slope", "orbit_gradient",
    "force_matches_orbit", "quadratic_origin", "cusp_origin"];
const GR_SOURCE: &str = "verification/mathlib/PhysicsNewtonianGravity.lean";
const GR_INPUT: &str = "tools/proof-view/chapter8_gravity.lean.inc";
const GR_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsNewtonianGravity.lean");
const GR_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_gravity.lean.inc");
const GR_NS: &str = "SignalY.ProofView.Chapter8Gravity";
const GR_MARKER: &str = r#""SY_CH8_GRAVITY_LIVE_OK""#;
const GR_CLAIMS: [&str; 5] = ["signed_acceleration", "two_snapshots", "doubling_quarters",
    "magnitude_loses_direction", "collision_excluded"];
const OR_SOURCE: &str = "verification/mathlib/PhysicsEffectivePotential.lean";
const OR_INPUT: &str = "tools/proof-view/chapter8_orbit.lean.inc";
const OR_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsEffectivePotential.lean");
const OR_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_orbit.lean.inc");
const OR_NS: &str = "SignalY.ProofView.Chapter8Orbit";
const OR_MARKER: &str = r#""SY_CH8_ORBIT_LIVE_OK""#;
const OR_CLAIMS: [&str; 5] = ["locked_parameters", "minimum_and_equality", "energy_readouts",
    "trajectory_follows_gravity", "same_radius_different_displacements"];
const SP_SOURCE: &str = "verification/mathlib/PhysicsLoopTransport.lean";
const SP_INPUT: &str = "tools/proof-view/chapter8_sphere.lean.inc";
const SP_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsLoopTransport.lean");
const SP_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_sphere.lean.inc");
const SP_NS: &str = "SignalY.ProofView.Chapter8Sphere";
const SP_MARKER: &str = r#""SY_CH8_SPHERE_LIVE_OK""#;
const SP_CLAIMS: [&str; 5] = ["forward_edges", "reverse_edges", "all_sites_tangent_unit",
    "same_site_different_vector", "reverse_recovers"];
const SP_GEOMETRY: [&str; 4] = ["xy_great_circle_edge", "xy_endpoint_matches_edge",
    "cycled_great_circle_edges", "cycled_endpoints_match_edges"];
const CU_SOURCE: &str = "verification/mathlib/PhysicsConnectionCurvature.lean";
const CU_INPUT: &str = "tools/proof-view/chapter8_curvature.lean.inc";
const CU_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsConnectionCurvature.lean");
const CU_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_curvature.lean.inc");
const CU_NS: &str = "SignalY.ProofView.Chapter8Curvature";
const CU_MARKER: &str = r#""SY_CH8_CURVATURE_LIVE_OK""#;
const CU_CLAIMS: [&str; 5] = ["directions_at_pin", "compare_terms", "flat_at_pin",
    "curved_at_pin", "identical_input_at_pin"];
const GE_SOURCE: &str = "verification/mathlib/PhysicsSphereGeodesics.lean";
const GE_INPUT: &str = "tools/proof-view/chapter8_geodesics.lean.inc";
const GE_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsSphereGeodesics.lean");
const GE_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_geodesics.lean.inc");
const GE_NS: &str = "SignalY.ProofView.Chapter8Geodesics";
const GE_MARKER: &str = r#""SY_CH8_GEODESICS_LIVE_OK""#;
const GE_CLAIMS: [&str; 5] = ["keep_reference_arc", "both_paths_geodesic", "start_positions",
    "quarter_positions", "finite_displacement_changes"];
const DV_SOURCE: &str = "verification/mathlib/PhysicsSphereDeviation.lean";
const DV_INPUT: &str = "tools/proof-view/chapter8_deviation.lean.inc";
const DV_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsSphereDeviation.lean");
const DV_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_deviation.lean.inc");
const DV_NS: &str = "SignalY.ProofView.Chapter8Deviation";
const DV_MARKER: &str = r#""SY_CH8_DEVIATION_LIVE_OK""#;
const DV_CLAIMS: [&str; 5] = ["pinned_equator", "regular_directions", "zero_rate_but_second_changes",
    "curvature_three_terms", "same_value_by_both_routes"];
const EX_SOURCE: &str = "verification/mathlib/PhysicsComovingExpansion.lean";
const EX_INPUT: &str = "tools/proof-view/chapter8_expansion.lean.inc";
const EX_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsComovingExpansion.lean");
const EX_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_expansion.lean.inc");
const EX_NS: &str = "SignalY.ProofView.Chapter8Expansion";
const EX_MARKER: &str = r#""SY_CH8_EXPANSION_LIVE_OK""#;
const EX_CLAIMS: [&str; 6] = ["slice_vectors", "slice_lengths", "inverse_at_both_scales",
    "same_length_opposite_direction", "same_readout_without_scale", "zero_scale_loses_displacement"];
const EX_TITLE: &str = "SIGNAL Y / CHAPTER 8.12 / EXPANDING SLICES";

const FC_SOURCE: &str = "verification/mathlib/PhysicsFieldConservation.lean";
const FC_INPUT: &str = "tools/proof-view/chapter8_conservation.lean.inc";
const FC_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsFieldConservation.lean");
const FC_INPUT_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_conservation.lean.inc");
const FC_NS: &str = "SignalY.ProofView.Chapter8Conservation";
const FC_MARKER: &str = r#""SY_CH8_CONSERVATION_LIVE_OK""#;
const FC_CLAIMS: [&str; 5] = ["same_values", "distinguish_derivatives", "both_field_jets",
    "constant_all_zero", "varying_is_gradient"];
const FC_TITLE: &str = "SIGNAL Y / CHAPTER 8.12 / LOCAL FIELD CONSERVATION";
const DV_TITLE: &str = "SIGNAL Y / CHAPTER 8.11 / GEODESIC DEVIATION";
const GE_TITLE: &str = "SIGNAL Y / CHAPTER 8.11 / NEIGHBORING GREAT-CIRCLE PATHS";
const CU_TITLE: &str = "SIGNAL Y / CHAPTER 8.10 / CONNECTION CURVATURE";
const SP_TITLE: &str = "SIGNAL Y / CHAPTER 8.10 / SPHERE LOOP TRANSPORT";
const OR_TITLE: &str = "SIGNAL Y / CHAPTER 8.9 / EFFECTIVE POTENTIAL AND CIRCULAR ORBIT";
const GR_TITLE: &str = "SIGNAL Y / CHAPTER 8.9 / NEWTONIAN GRAVITY";
pub(super) const RD_TITLE: &str = "SIGNAL Y / CHAPTER 8.8 / RADIAL FORCE AND ZERO DISTANCE";
pub(super) const AR_TITLE: &str = "SIGNAL Y / CHAPTER 8.8 / CENTRAL FORCE AND SWEPT AREA";
pub(super) const TQ_TITLE: &str = "SIGNAL Y / CHAPTER 8.8 / FORCE AND TORQUE";
pub(super) const EQ_TITLE: &str = "SIGNAL Y / CHAPTER 8.7 / RELATIVE EQUILIBRIUM";
pub(super) const EN_TITLE: &str = "SIGNAL Y / CHAPTER 8.7 / NEWTONIAN ENERGY";
pub(super) const MOM_TITLE: &str = "SIGNAL Y / CHAPTER 8.6 / NEWTONIAN MOMENTUM";
pub(super) const CLOCK_TITLE: &str = "SIGNAL Y / CHAPTER 8.5 / PROPER TIME";
const CHAIN_SOURCE: &str = "verification/mathlib/PhysicsCausalChains.lean";
const CHAIN_INPUT: &str = "tools/proof-view/chapter8_causal.lean.inc";
const CHAIN_SOURCE_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsCausalChains.lean");
const CHAIN_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_causal.lean.inc");
const CHAIN_NS: &str = "SignalY.ProofView.Chapter8Chain";
const CHAIN_MARKER: &str = "\"SY_CH8_CHAIN_LIVE_OK\"";
const CHAIN_CLAIMS: [&str; 7] = ["spacelike_pair_stays_out", "stationary_timelike",
    "excursion_timelike", "exact_endpoints", "telescope_both", "same_endpoints_different_midpoints",
    "future_endpoints"];
pub(super) const CHAIN_TITLE: &str = "SIGNAL Y / CHAPTER 8.4 / ORDERED CAUSAL CHAIN";
const LORENTZ: &str = "verification/mathlib/PhysicsLorentzIntervals.lean";
const FRAME: &str = "verification/mathlib/PhysicsFrameInvariant.lean";
const MINK_INPUT: &str = "tools/proof-view/chapter8_minkowski.lean.inc";
const LORENTZ_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsLorentzIntervals.lean");
const FRAME_PIN: &str = include_str!("../../../../verification/mathlib/PhysicsFrameInvariant.lean");
const MINK_PIN: &str = include_str!("../../../../tools/proof-view/chapter8_minkowski.lean.inc");
const MINK_NS: &str = "SignalY.ProofView.Chapter8Minkowski";
const MINK_MARKER: &str = "\"SY_CH8_MINKOWSKI_LIVE_OK\"";
const MINK_CLAIMS: [&str; 7] = ["same_pair_lift", "unboosted_readout", "boosted_readout",
    "same_signed_interval", "inverse_recovers_difference", "inverse_recovers_events",
    "zero_interval_does_not_select_event_difference"];
pub(super) const MINK_TITLE: &str = "SIGNAL Y / CHAPTER 8.3 / MINKOWSKI FRAME";
const NAMESPACE: &str = "SignalY.ProofView.Chapter8Relative";
const MARKER: &str = "\"SY_CH8_RELATIVE_LIVE_OK\"";
const CLAIMS: [&str; 6] = ["endpoint_rows", "a_rate", "b_rate", "relative_rate", "held_gap", "singleton_gate"];
pub(super) const TITLE: &str = "SIGNAL Y / CHAPTER 8.1 / RELATIVE MOVEMENT";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Stage { Relative, Rotating, Minkowski, Causal, Clock, Momentum, Energy, Equilibrium, Torque, Area, Radial, Gravity, Orbit, Sphere, Curvature, Geodesics, Deviation, Conservation, Expansion }
const STAGES: [Stage; 5] = [Stage::Relative, Stage::Rotating, Stage::Minkowski, Stage::Causal, Stage::Clock];
impl Stage {
    pub(super) fn side_branch(self) -> bool { matches!(self, Self::Momentum | Self::Energy | Self::Equilibrium | Self::Torque | Self::Area | Self::Radial | Self::Gravity | Self::Orbit | Self::Sphere | Self::Curvature | Self::Geodesics | Self::Deviation | Self::Conservation | Self::Expansion) }
    fn index(self) -> usize {
        match self { Self::Relative => 0, Self::Rotating => 1, Self::Minkowski => 2, Self::Causal => 3, Self::Clock => 4, Self::Momentum => 5, Self::Energy => 6, Self::Equilibrium => 7, Self::Torque => 8, Self::Area => 9, Self::Radial => 10, Self::Gravity => 11, Self::Orbit => 12, Self::Sphere => 13, Self::Curvature => 14, Self::Geodesics => 15, Self::Deviation => 16, Self::Conservation => 17, Self::Expansion => 18 }
    }
    pub(super) fn primary_claims(self)->(&'static str,&'static [&'static str],&'static str) {
        match self {
            Self::Relative=>(NAMESPACE,&CLAIMS,INPUT_PIN),
            Self::Rotating=>(ROT_NS,&ROT_CLAIMS,ROT_INPUT_PIN),
            Self::Minkowski=>(MINK_NS,&MINK_CLAIMS,MINK_PIN),
            Self::Causal=>(CHAIN_NS,&CHAIN_CLAIMS,CHAIN_PIN),
            Self::Clock=>(CLOCK_NS,&CLOCK_CLAIMS,CLOCK_PIN),
            Self::Momentum=>(MOM_NS,&MOM_CLAIMS,MOM_INPUT_PIN),
            Self::Energy=>(EN_NS,&EN_CLAIMS,EN_INPUT_PIN),
            Self::Equilibrium=>(EQ_NS,&EQ_CLAIMS,EQ_INPUT_PIN),
            Self::Torque=>(TQ_NS,&TQ_CLAIMS,TQ_INPUT_PIN),
            Self::Area=>(AR_NS,&AR_CLAIMS,AR_INPUT_PIN),
            Self::Radial=>(RD_NS,&RD_CLAIMS,RD_INPUT_PIN),
            Self::Gravity=>(GR_NS,&GR_CLAIMS,GR_INPUT_PIN),
            Self::Orbit=>(OR_NS,&OR_CLAIMS,OR_INPUT_PIN),
            Self::Sphere=>(SP_NS,&SP_CLAIMS,SP_INPUT_PIN),
            Self::Curvature=>(CU_NS,&CU_CLAIMS,CU_INPUT_PIN),
            Self::Geodesics=>(GE_NS,&GE_CLAIMS,GE_INPUT_PIN),
            Self::Deviation=>(DV_NS,&DV_CLAIMS,DV_INPUT_PIN),
            Self::Conservation=>(FC_NS,&FC_CLAIMS,FC_INPUT_PIN),
            Self::Expansion=>(EX_NS,&EX_CLAIMS,EX_INPUT_PIN),
        }
    }
    pub(super) fn title(self) -> &'static str {
        match self { Self::Relative => TITLE, Self::Rotating => ROT_TITLE, Self::Minkowski => MINK_TITLE, Self::Causal => CHAIN_TITLE, Self::Clock => CLOCK_TITLE, Self::Momentum => MOM_TITLE, Self::Energy => EN_TITLE, Self::Equilibrium => EQ_TITLE, Self::Torque => TQ_TITLE, Self::Area => AR_TITLE, Self::Radial => RD_TITLE, Self::Gravity => GR_TITLE, Self::Orbit => OR_TITLE, Self::Sphere => SP_TITLE, Self::Curvature => CU_TITLE, Self::Geodesics => GE_TITLE, Self::Deviation => DV_TITLE, Self::Conservation => FC_TITLE, Self::Expansion => EX_TITLE }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Replay { Idle, Queued, Running, Complete, Failed(Stage), Paused }

pub(super) struct Route {
    pub(super) stage: Stage,
    checks: [Check; STAGES.len() + 14],
    previous_main: Stage,
    momentum_at_end: bool,
    sphere_step: usize,
    geodesics_at_end: bool,
    deviation_curvature: bool,
    conservation_varying: bool,
    expansion_later: bool,
    field: FieldEditor,
    replay: Replay,
    setup: SharedSetup,
}
impl Route {
    pub(super) fn new() -> Self {
        Self { stage: Stage::Relative, previous_main: Stage::Relative, momentum_at_end: false, sphere_step: 0, geodesics_at_end: false, deviation_curvature: false, conservation_varying: false, expansion_later: false, field: FieldEditor::default(), checks: std::array::from_fn(|_| Check::Ready), replay: Replay::Idle, setup: Arc::default() }
    }
    fn blocked(&self) -> Option<&'static str> {
        if self.stage.side_branch() {
            const GATES: [&str; 13] = ["GATED / FIRST CHECK §8.6 MOMENTUM",
                "GATED / FIRST CHECK THE §8.7 ENERGY COMPARISON",
                "GATED / FIRST CHECK THE §8.7 EQUILIBRIUM COMPARISON",
                "GATED / FIRST CHECK THE §8.8 TORQUE COMPARISON",
                "GATED / FIRST CHECK THE §8.8 SWEPT AREA COMPARISON",
                "GATED / FIRST CHECK THE §8.8 RADIAL FORCE",
                "GATED / FIRST CHECK THE §8.9 INVERSE-SQUARE LAW",
                "GATED / FIRST CHECK THE §8.9 CIRCULAR ORBIT",
                "GATED / FIRST CHECK THE §8.10 SPHERE LOOP",
                "GATED / FIRST CHECK THE §8.10 CURVATURE COMPARISON",
                "GATED / FIRST CHECK THE §8.11 GREAT-CIRCLE PATHS",
                "GATED / FIRST CHECK THE §8.11 DEVIATION COMPARISON",
                "GATED / FIRST CHECK THE FIELD JETS PANEL"];
            return self.checks[STAGES.len()..self.stage.index()].iter()
                .position(|c| !matches!(c, Check::Proved)).map(|i| GATES[i]);
        }
        const GATES: [&str; 4] = ["GATED / FIRST CHECK THE §8.1 SOURCE MOVE",
            "GATED / FIRST CHECK THE §8.2 ROTATING FRAME",
            "GATED / FIRST CHECK THE §8.3 SPACETIME REPRESENTATION",
            "GATED / FIRST CHECK THE §8.4 ORDERED LEGS"];
        self.checks[..self.stage.index()].iter().position(|c| !matches!(c, Check::Proved))
            .map(|i| GATES[i])
    }
    fn busy(&self) -> bool { self.checks.iter().any(|c| matches!(c, Check::Checking(_))) }
    fn lane_busy(&self) -> bool {
        if self.stage.side_branch() {
            self.checks[STAGES.len()..].iter().any(|c| matches!(c, Check::Checking(_)))
        } else { self.busy() }
    }
    fn replay_active(&self) -> bool { matches!(self.replay, Replay::Queued | Replay::Running) }
    pub(super) fn check(&self) -> &Check { &self.checks[self.stage.index()] }
    pub(super) fn reached_all(&self) -> bool { self.replay == Replay::Complete }
    pub(super) fn select(&mut self, stage: Stage) {
        if self.replay_active() { return; }
        self.stage = stage;
        self.ensure_started();
    }
    pub(super) fn toggle_momentum(&mut self) {
        if self.replay_active() { return; }
        if self.stage.side_branch() {
            self.select(self.previous_main);
        } else {
            self.previous_main = self.stage;
            self.select(Stage::Momentum);
        }
    }
    pub(super) fn toggle_energy(&mut self) {
        match self.stage {
            Stage::Momentum => self.select(Stage::Energy),
            Stage::Energy => self.select(Stage::Momentum),
            _ => {}
        }
    }
    pub(super) fn toggle_equilibrium(&mut self) {
        match self.stage {
            Stage::Energy => self.select(Stage::Equilibrium),
            Stage::Equilibrium => self.select(Stage::Energy),
            _ => {}
        }
    }
    pub(super) fn toggle_torque(&mut self) {
        match self.stage {
            Stage::Equilibrium => self.select(Stage::Torque),
            Stage::Torque => self.select(Stage::Equilibrium),
            _ => {}
        }
    }
    pub(super) fn toggle_area(&mut self) {
        match self.stage {
            Stage::Torque => self.select(Stage::Area),
            Stage::Area => self.select(Stage::Torque),
            _ => {}
        }
    }
    pub(super) fn toggle_radial(&mut self) {
        match self.stage {
            Stage::Area => self.select(Stage::Radial),
            Stage::Radial => self.select(Stage::Area),
            _ => {}
        }
    }
    pub(super) fn toggle_gravity(&mut self) {
        match self.stage {
            Stage::Radial => self.select(Stage::Gravity),
            Stage::Gravity => self.select(Stage::Radial),
            _ => {}
        }
    }
    pub(super) fn toggle_orbit(&mut self) {
        match self.stage {
            Stage::Gravity => self.select(Stage::Orbit),
            Stage::Orbit => self.select(Stage::Gravity),
            _ => {}
        }
    }
    pub(super) fn toggle_sphere(&mut self) {
        match self.stage {
            Stage::Orbit => self.select(Stage::Sphere),
            Stage::Sphere => self.select(Stage::Orbit),
            _ => {}
        }
    }
    pub(super) fn toggle_curvature(&mut self) {
        match self.stage {
            Stage::Sphere => {
                self.momentum_at_end = false;
                self.select(Stage::Curvature);
            }
            Stage::Curvature => self.select(Stage::Sphere),
            _ => {}
        }
    }
    pub(super) fn toggle_geodesics(&mut self) {
        match self.stage {
            Stage::Curvature => self.select(Stage::Geodesics),
            Stage::Geodesics => self.select(Stage::Curvature),
            _ => {}
        }
    }
    pub(super) fn toggle_deviation(&mut self) {
        match self.stage {
            Stage::Geodesics => self.select(Stage::Deviation),
            Stage::Deviation => self.select(Stage::Geodesics),
            _ => {}
        }
    }
    pub(super) fn toggle_conservation(&mut self) {
        match self.stage {
            Stage::Deviation => self.select(Stage::Conservation),
            Stage::Conservation => self.select(Stage::Deviation),
            _ => {}
        }
    }

    pub(super) fn field_key(&mut self, code: K) -> bool {
        if self.stage != Stage::Conservation { return false; }
        if !self.field.open {
            if !matches!(code,K::Char('i'|'I')) { return false; }
            if self.blocked().is_none() && matches!(self.check(), Check::Proved) {
                self.field.open=true;
            }
            return true;
        }
        match code {
            K::Esc => self.field.open=false,
            K::Tab|K::BackTab|K::Up|K::Down => self.field.selected=1-self.field.selected,
            K::Enter => self.field.submit(),
            K::Backspace if self.field.worker.is_none() => {
                self.field.rows[self.field.selected].pop();
                self.field.result=None;
            }
            K::Delete if self.field.worker.is_none() => {
                self.field.rows[self.field.selected].clear();
                self.field.result=None;
            }
            K::Char(c) if self.field.worker.is_none() &&
                (c.is_ascii_digit() || matches!(c,'-'|'+'|'/'|' ')) => {
                let row=&mut self.field.rows[self.field.selected];
                if row.len()<60 { row.push(c); self.field.result=None; }
            }
            _=>{}
        }
        true
    }

    pub(super) fn toggle_expansion(&mut self) {
        match self.stage {
            Stage::Conservation => self.select(Stage::Expansion),
            Stage::Expansion => self.select(Stage::Conservation),
            _ => {}
        }
    }

    // The standalone viewer advances exact display frames only after the stage is proved.
    pub(super) fn watch_frame(&mut self, stage: Stage, frame: usize) {
        self.stage = stage;
        self.momentum_at_end = frame != 0;
        self.sphere_step = frame.min(3);
        self.geodesics_at_end = frame != 0;
        self.deviation_curvature = frame != 0;
        self.conservation_varying = frame != 0;
        self.expansion_later = frame != 0;
    }
    pub(super) fn editing(&self) -> bool { self.field.open }
    pub(super) fn worker_idle(&self) -> bool { !self.busy() && self.field.worker.is_none() }
    pub(super) fn currently_checking(&self) -> bool { self.busy() || self.field.worker.is_some() }
    // Used only by the read-only archive renderer; never passed to the live scheduler.
    pub(super) fn display_recorded_prefix(&mut self, stages: impl IntoIterator<Item=Stage>) {
        for stage in stages { self.checks[stage.index()]=Check::Proved; }
    }
    pub(super) fn navigate(&mut self, forward: bool) {
        if self.stage == Stage::Expansion {
            if matches!(self.check(), Check::Proved) && self.blocked().is_none() {
                self.expansion_later = forward;
            }
            return;
        }
        if self.stage == Stage::Conservation {
            if matches!(self.check(), Check::Proved) && self.blocked().is_none() {
                self.conservation_varying = forward;
            }
            return;
        }
        if self.stage == Stage::Deviation {
            if matches!(self.check(), Check::Proved) && self.blocked().is_none() {
                self.deviation_curvature = forward;
            }
            return;
        }
        if self.stage == Stage::Geodesics {
            if matches!(self.check(), Check::Proved) && self.blocked().is_none() {
                self.geodesics_at_end = forward;
            }
            return;
        }
        if self.stage == Stage::Curvature {
            if matches!(self.check(), Check::Proved) && self.blocked().is_none() {
                self.momentum_at_end = forward;
            }
            return;
        }
        if self.stage == Stage::Sphere {
            if matches!(self.check(), Check::Proved) && self.blocked().is_none() {
                self.sphere_step = if forward { (self.sphere_step + 1).min(3) }
                    else { self.sphere_step.saturating_sub(1) };
            }
            return;
        }
        if self.stage.side_branch() {
            self.momentum_at_end = forward;
            return;
        }
        let i = self.stage.index();
        self.select(STAGES[if forward { (i+1).min(STAGES.len()-1) } else { i.saturating_sub(1) }]);
    }
    pub(super) fn ensure_started(&mut self) {
        if !matches!(self.check(), Check::Ready) || self.lane_busy()
            || self.blocked().is_some() { return; }
        // Run all can adopt the in-flight F7 check and its launcher setup.
        let setup = (self.replay_active() || (self.stage == Stage::Relative
            && self.replay == Replay::Idle)).then(|| Arc::clone(&self.setup));
        self.checks[self.stage.index()].start(self.stage, setup);
    }
    pub(super) fn recheck(&mut self) {
        if self.replay_active() || self.blocked().is_some()
            || matches!(self.check(), Check::Checking(_))
            || self.lane_busy() { return; }
        let i = self.stage.index();
        if self.stage.side_branch() {
            for check in &mut self.checks[i+1..] { *check = Check::Ready; }
        } else {
            self.replay = Replay::Idle;
            for c in &mut self.checks[i+1..STAGES.len()] { *c = Check::Ready; }
        }
        if self.stage == Stage::Sphere { self.sphere_step = 0; }
        self.checks[i].start(self.stage, None);
    }
    fn restart_replay(&mut self) {
        debug_assert!(!self.busy());
        for c in &mut self.checks[..STAGES.len()] { *c = Check::Ready; }
        self.stage = Stage::Relative;
        self.replay = Replay::Running;
        self.setup = Arc::default();
        self.ensure_started();
    }
    pub(super) fn run_all(&mut self) {
        if self.replay_active() { return; }
        if matches!(self.checks[0], Check::Checking(_))
            && self.checks[STAGES.len()..].iter().all(|c| !matches!(c, Check::Checking(_)))
            && self.checks[1..STAGES.len()].iter().all(|c| matches!(c, Check::Ready)) {
            // F7 already started the first fresh check. Adopt it rather than running it twice.
            self.stage = Stage::Relative;
            self.replay = Replay::Running;
        } else if self.busy() {
            // Let a manually started check finish before replacing the session results.
            self.replay = Replay::Queued;
        } else {
            self.restart_replay();
        }
    }
    pub(super) fn leave(&mut self) {
        if self.replay_active() { self.replay = Replay::Paused; }
    }
    fn replay_label(&self) -> String {
        if self.stage.side_branch() && !self.replay_active() { return String::new(); }
        match self.replay {
            Replay::Idle => String::new(),
            Replay::Queued => "RUN ALL QUEUED / waiting for the active check".into(),
            Replay::Running => format!("RUN ALL / step {} of {}", self.stage.index()+1, STAGES.len()),
            Replay::Complete => "RUN ALL COMPLETE / five fresh Lean gates passed".into(),
            Replay::Failed(stage) => format!("RUN ALL STOPPED / step {} did not pass", stage.index()+1),
            Replay::Paused => "RUN ALL PAUSED / no further checks scheduled".into(),
        }
    }
    pub(super) fn poll(&mut self) -> bool {
        let field_changed = self.field.poll();
        let mut changed = false;
        for c in &mut self.checks { changed |= c.poll(); }
        if !changed { return field_changed; }
        match self.replay {
            Replay::Queued if !self.busy() => self.restart_replay(),
            Replay::Running => match self.check() {
                Check::Proved => {
                    if let Some(&next) = STAGES.get(self.stage.index()+1) {
                        self.stage = next;
                        self.ensure_started();
                    } else { self.replay = Replay::Complete; }
                }
                Check::Stopped(_) => self.replay = Replay::Failed(self.stage),
                _ => {}
            },
            Replay::Paused => {},
            _ => self.ensure_started(),
        }
        true
    }
}

#[derive(Debug)]
pub(super) enum Check {
    Ready,
    Checking(Receiver<Result<(), String>>),
    Proved,
    Stopped(String),
}
impl Check {
    fn start(&mut self, stage: Stage, setup: Option<SharedSetup>) {
        if matches!(self, Self::Checking(_)) { return; }
        let (tx, rx) = mpsc::channel();
        *self = Self::Checking(rx);
        thread::spawn(move || { let _ = tx.send(live_check(stage, setup.as_deref())); });
    }
    pub(super) fn poll(&mut self) -> bool {
        if let Self::Checking(rx) = self {
            *self = match rx.try_recv() {
                Ok(Ok(())) => Self::Proved,
                Ok(Err(e)) => Self::Stopped(e),
                Err(mpsc::TryRecvError::Disconnected) => Self::Stopped("Lean worker ended without a result.".into()),
                Err(mpsc::TryRecvError::Empty) => return false,
            };
            return true;
        }
        false
    }
    fn banner(&self, stage: Stage) -> (&str, Color) {
        match self {
            Self::Ready => ("NOT CHECKED", DIM),
            Self::Checking(_) => ("CHECKING IN LEAN", CYAN),
            Self::Proved => (match stage {
                Stage::Minkowski | Stage::Causal => "PROVED / 7 LIVE LEAN CHECKS",
                Stage::Clock | Stage::Equilibrium | Stage::Gravity | Stage::Orbit | Stage::Curvature | Stage::Geodesics | Stage::Deviation | Stage::Conservation => "PROVED / 5 LIVE LEAN CHECKS",
                Stage::Sphere => "PROVED / 9 LIVE LEAN CHECKS",
                _ => "PROVED / 6 LIVE LEAN CHECKS",
            }, GREEN),
            Self::Stopped(_) => ("GATED / LIVE CHECK DID NOT FINISH", GOLD),
        }
    }
}

fn verify_source(read: &str, pin: &str, path: &str) -> Result<(), String> {
    if read.replace("\r\n", "\n") != pin.replace("\r\n", "\n") {
        return Err(format!("Source differs from the viewer pin: {path}"));
    }
    Ok(())
}
fn check_pin(root: &Path, path: &str, pin: &str) -> Result<(), String> {
    let read = std::fs::read_to_string(root.join(path)).map_err(|e| format!("{path}: {e}"))?;
    verify_source(&read, pin, path)
}
fn parse_reports(text: &str, ns: &str, marker: &str, claims: &[&str]) -> Result<(), String> {
    if text.lines().filter(|l| l.trim() == marker).count() != 1 {
        return Err("Lean did not emit the unique completion receipt.".into());
    }
    if text.contains("warning:") || text.contains("error:") || text.contains("sorryAx") {
        return Err("Lean reported a diagnostic or unexpected placeholder.".into());
    }
    for c in claims {
        let key = format!("'{ns}.{c}' ");
        let mut reports = text.lines().filter(|line| line.starts_with(&key));
        let Some(line) = reports.next() else { return Err(format!("Missing Lean report for {c}.")); };
        if reports.next().is_some() { return Err(format!("Duplicate Lean report for {c}.")); }
        let clause = &line[key.len()..];
        if clause == "does not depend on any axioms" { continue; }
        if !clause.starts_with("depends on axioms: [") {
            return Err(format!("Malformed Lean report for {c}."));
        }
        let report = text.split_once(&key).unwrap().1;
        let axes = report.strip_prefix("depends on axioms: [")
            .and_then(|r| r.split_once(']')).map(|(axes, _)| axes);
        if !axes.is_some_and(|r| r.split(',').all(|a|
            matches!(a.trim(), "propext" | "Classical.choice" | "Quot.sound"))) {
            return Err(format!("Unexpected axiom in {c}."));
        }
    }
    Ok(())
}

fn source_for(stage: Stage) -> Result<String, String> {
    if stage == Stage::Expansion {
        let expansion = EX_SOURCE_PIN.replace("\r\n", "\n");
        let (imports, body) = expansion.split_once("\n\n")
            .ok_or("Missing expansion import block.")?;
        let imports = imports.strip_prefix("import PhysicsRelationalKinematics\n")
            .ok_or("Expected the pinned kinematics import for expansion.")?;
        return Ok(format!("{imports}\n{SOURCE_PIN}\n{body}\n{EX_INPUT_PIN}"));
    }
    // The sphere uses its own transport law, not the preceding Newtonian orbit.
    if stage == Stage::Sphere { return Ok(format!("{SP_SOURCE_PIN}\n{SP_INPUT_PIN}")); }
    if stage == Stage::Curvature { return Ok(format!("{CU_SOURCE_PIN}\n{CU_INPUT_PIN}")); }
    if stage == Stage::Conservation { return Ok(format!("{FC_SOURCE_PIN}\n{FC_INPUT_PIN}")); }
    if matches!(stage, Stage::Geodesics | Stage::Deviation) {
        // Inline the exact sphere source to preserve the reference arc witness.
        let dependency = GE_SOURCE_PIN.lines().next().unwrap_or("");
        if dependency != "import PhysicsLoopTransport" {
            return Err("Expected the pinned sphere import in the geodesic source.".into());
        }
        let geodesics = GE_SOURCE_PIN.lines().skip(1).collect::<Vec<_>>().join("\n");
        if stage == Stage::Geodesics {
            return Ok(format!("{SP_SOURCE_PIN}\n{geodesics}\n{GE_INPUT_PIN}"));
        }
        if DV_SOURCE_PIN.lines().next() != Some("import PhysicsSphereGeodesics") {
            return Err("Expected the pinned great-circle import in the deviation source.".into());
        }
        let deviation = DV_SOURCE_PIN.lines().skip(1).collect::<Vec<_>>().join("\n");
        return Ok(format!("{SP_SOURCE_PIN}\n{geodesics}\n{deviation}\n{DV_INPUT_PIN}"));
    }
    if stage == Stage::Momentum { return Ok(format!("{MOM_SOURCE_PIN}\n{MOM_INPUT_PIN}")); }
    if stage.side_branch() {
        let mut imports = String::new();
        let mut body = String::new();
        let mut sources = vec![MOM_SOURCE_PIN, EN_SOURCE_PIN, MOM_INPUT_PIN, EN_INPUT_PIN];
        if stage.index() >= Stage::Equilibrium.index() { sources.extend([EQ_SOURCE_PIN, EQ_INPUT_PIN]); }
        if stage.index() >= Stage::Torque.index() { sources.extend([TQ_SOURCE_PIN, TQ_INPUT_PIN]); }
        if stage.index() >= Stage::Area.index() { sources.extend([AR_SOURCE_PIN, AR_INPUT_PIN]); }
        if stage.index() >= Stage::Radial.index() { sources.extend([RD_SOURCE_PIN, RD_INPUT_PIN]); }
        if stage.index() >= Stage::Gravity.index() { sources.extend([GR_SOURCE_PIN, GR_INPUT_PIN]); }
        if stage == Stage::Orbit { sources.extend([OR_SOURCE_PIN, OR_INPUT_PIN]); }
        for source in sources {
            for line in source.lines() {
                if matches!(line, "import PhysicsTwoBodyMomentum" | "import PhysicsAngularMomentum" | "import PhysicsRadialPotential" | "import PhysicsSweptArea") { continue; }
                let output = if line.starts_with("import ") { &mut imports } else { &mut body };
                output.push_str(line);
                output.push('\n');
            }
            body.push('\n');
        }
        return Ok(imports + &body);
    }
    if stage == Stage::Relative { return Ok(format!("{SOURCE_PIN}\n{INPUT_PIN}")); }
    // The files are exact pinned inputs. Lift only their leading import lines,
    // because Lean requires all imports before the first declaration in stdin.
    let mut imports = String::new();
    let mut bodies = String::new();
    let mut append = |source: &str| {
        for line in source.lines() {
            if line.starts_with("import ") {
                if !matches!(line, "import PhysicsLorentzIntervals" | "import PhysicsCausalChains") {
                    imports.push_str(line);
                    imports.push('\n');
                }
            } else {
                bodies.push_str(line);
                bodies.push('\n');
            }
        }
        bodies.push('\n');
    };
    append(SOURCE_PIN);
    append(ROT_SOURCE_PIN);
    append(INPUT_PIN);
    append(ROT_INPUT_PIN);
    if matches!(stage, Stage::Minkowski | Stage::Causal | Stage::Clock) {
        append(LORENTZ_PIN);
        append(FRAME_PIN);
        append(MINK_PIN);
    }
    if matches!(stage, Stage::Causal | Stage::Clock) {
        append(CHAIN_SOURCE_PIN);
        append(CHAIN_PIN);
    }
    if stage == Stage::Clock {
        append(CLOCK_SOURCE_PIN);
        append(CLOCK_PIN);
    }
    Ok(imports + &bodies)
}


// Share only launcher setup within a run, not proof input or results.
type SetupSlot = OnceLock<Result<LeanSetup, String>>;
type SharedSetup = Arc<SetupSlot>;
const CONFIG: [&str; 3] = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"];
const ENV_KEYS: [&str; 9] = ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT",
    "LEAN_GITHASH", "LEAN_AR", "LEAN_CC", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"];
type Environment = std::collections::BTreeMap<String, String>;

struct LeanSetup {
    exe: std::path::PathBuf,
    env: Environment,
    config: Vec<Vec<u8>>,
}
fn config_bytes(lane: &Path) -> Result<Vec<Vec<u8>>, String> {
    CONFIG.iter().map(|name| std::fs::read(lane.join(name))
        .map_err(|e| format!("Could not read Lean configuration {name}: {e}"))).collect()
}
fn parse_lake_setup(text: &str) -> Result<Environment, String> {
    let mut env = Environment::new();
    for line in text.lines() {
        let Some((key, value)) = line.split_once('=') else {
            return Err("Malformed Lake environment output.".into());
        };
        let key = if cfg!(windows) { key.to_ascii_uppercase() } else { key.to_owned() };
        if ENV_KEYS.contains(&key.as_str()) && env.insert(key, value.into()).is_some() {
            return Err("Duplicate Lake environment setting.".into());
        }
    }
    for key in ["LEAN_SYSROOT", "LEAN_PATH", "PATH"] {
        if env.get(key).is_none_or(|v| v.trim().is_empty()) {
            return Err(format!("Lake did not supply {key}."));
        }
    }
    if !Path::new(&env["LEAN_SYSROOT"]).is_absolute() {
        return Err("Lake returned a non-absolute Lean system root.".into());
    }
    Ok(env)
}
impl LeanSetup {
    fn capture(lane: &Path) -> Result<Self, String> {
        let config = config_bytes(lane)?;
        let output = Command::new("lake").arg("env").current_dir(lane)
            .stdin(Stdio::null()).output().map_err(|e| format!("Could not launch Lake: {e}"))?;
        if !output.status.success() || !output.stderr.is_empty() {
            return Err(format!("Lake setup did not complete cleanly ({}).", output.status));
        }
        let text = std::str::from_utf8(&output.stdout).map_err(|_| "Lake setup output is not UTF-8.")?;
        let env = parse_lake_setup(text)?;
        let exe = Path::new(&env["LEAN_SYSROOT"]).join("bin")
            .join(if cfg!(windows) { "lean.exe" } else { "lean" });
        if !exe.is_file() { return Err("Lean executable not found in Lake's system root.".into()); }
        let setup = Self { exe, env, config };
        setup.verify(lane)?;
        Ok(setup)
    }

    fn verify(&self, lane: &Path) -> Result<(), String> {
        if config_bytes(lane)? != self.config {
            return Err("Lean project configuration changed during replay. Restart Run all.".into());
        }
        Ok(())
    }
}

fn live_check(stage: Stage, slot: Option<&SetupSlot>) -> Result<(), String> {
    let root = repo_root();
    let pins = || {
        if stage == Stage::Expansion {
            check_pin(root, SOURCE, SOURCE_PIN)?;
            check_pin(root, EX_SOURCE, EX_SOURCE_PIN)?;
            check_pin(root, EX_INPUT, EX_INPUT_PIN)?;
            return Ok(());
        }
        if stage == Stage::Conservation {
            check_pin(root, FC_SOURCE, FC_SOURCE_PIN)?;
            check_pin(root, FC_INPUT, FC_INPUT_PIN)?;
            return Ok(());
        }
        if matches!(stage, Stage::Geodesics | Stage::Deviation) {
            check_pin(root, SP_SOURCE, SP_SOURCE_PIN)?;
            check_pin(root, GE_SOURCE, GE_SOURCE_PIN)?;
            if stage == Stage::Deviation {
                check_pin(root, DV_SOURCE, DV_SOURCE_PIN)?;
                check_pin(root, DV_INPUT, DV_INPUT_PIN)?;
            } else {
                check_pin(root, GE_INPUT, GE_INPUT_PIN)?;
            }
            return Ok(());
        }
        if stage == Stage::Curvature {
            check_pin(root, CU_SOURCE, CU_SOURCE_PIN)?;
            check_pin(root, CU_INPUT, CU_INPUT_PIN)?;
            return Ok(());
        }
        if stage == Stage::Sphere {
            check_pin(root, SP_SOURCE, SP_SOURCE_PIN)?;
            check_pin(root, SP_INPUT, SP_INPUT_PIN)?;
            return Ok(());
        }
        if stage.side_branch() {
            check_pin(root, MOM_SOURCE, MOM_SOURCE_PIN)?;
            check_pin(root, MOM_INPUT, MOM_INPUT_PIN)?;
            if stage.index() >= Stage::Energy.index() {
                check_pin(root, EN_SOURCE, EN_SOURCE_PIN)?;
                check_pin(root, EN_INPUT, EN_INPUT_PIN)?;
            }
            if stage.index() >= Stage::Equilibrium.index() {
                check_pin(root, EQ_SOURCE, EQ_SOURCE_PIN)?;
                check_pin(root, EQ_INPUT, EQ_INPUT_PIN)?;
            }
            if stage.index() >= Stage::Torque.index() {
                check_pin(root, TQ_SOURCE, TQ_SOURCE_PIN)?;
                check_pin(root, TQ_INPUT, TQ_INPUT_PIN)?;
            }
            if stage.index() >= Stage::Area.index() {
                check_pin(root, AR_SOURCE, AR_SOURCE_PIN)?;
                check_pin(root, AR_INPUT, AR_INPUT_PIN)?;
            }
            if stage.index() >= Stage::Radial.index() {
                check_pin(root, RD_SOURCE, RD_SOURCE_PIN)?;
                check_pin(root, RD_INPUT, RD_INPUT_PIN)?;
            }
            if stage.index() >= Stage::Gravity.index() {
                check_pin(root, GR_SOURCE, GR_SOURCE_PIN)?;
                check_pin(root, GR_INPUT, GR_INPUT_PIN)?;
            }
            if stage == Stage::Orbit {
                check_pin(root, OR_SOURCE, OR_SOURCE_PIN)?;
                check_pin(root, OR_INPUT, OR_INPUT_PIN)?;
            }
            return Ok(());
        }
        check_pin(root, SOURCE, SOURCE_PIN)?;
        check_pin(root, INPUT, INPUT_PIN)?;
        if stage != Stage::Relative {
            check_pin(root, ROT_SOURCE, ROT_SOURCE_PIN)?;
            check_pin(root, ROT_INPUT, ROT_INPUT_PIN)?;
        }
        if matches!(stage, Stage::Minkowski | Stage::Causal | Stage::Clock) {
            check_pin(root, LORENTZ, LORENTZ_PIN)?;
            check_pin(root, FRAME, FRAME_PIN)?;
            check_pin(root, MINK_INPUT, MINK_PIN)?;
        }
        if matches!(stage, Stage::Causal | Stage::Clock) {
            check_pin(root, CHAIN_SOURCE, CHAIN_SOURCE_PIN)?;
            check_pin(root, CHAIN_INPUT, CHAIN_PIN)?;
        }
        if stage == Stage::Clock {
            check_pin(root, CLOCK_SOURCE, CLOCK_SOURCE_PIN)?;
            check_pin(root, CLOCK_INPUT, CLOCK_PIN)?;
        }
        Ok::<(), String>(())
    };
    pins()?;
    let lane = root.join("verification/mathlib");
    let setup = slot.map(|slot| slot.get_or_init(|| LeanSetup::capture(&lane))
        .as_ref().map_err(|e| e.clone())).transpose()?;
    let mut command = if let Some(setup) = setup {
        setup.verify(&lane)?;
        let mut command = Command::new(&setup.exe);
        command.envs(&setup.env);
        command
    } else {
        let mut command = Command::new("lake");
        command.args(["env", "lean"]);
        command
    };
    let mut child = command.args(["--trust=0", "--stdin"])
        .current_dir(&lane).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn().map_err(|e| format!("Could not launch Lean: {e}"))?;
    let source = source_for(stage)?;
    let written = child.stdin.take().unwrap().write_all(source.as_bytes());
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    let text = String::from_utf8_lossy(&output.stdout);
    let err = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() || !err.trim().is_empty() {
        return Err(format!("Lean exited {}. {} {}", output.status, text.trim(), err.trim()));
    }
    written.map_err(|e| e.to_string())?;
    if stage == Stage::Expansion {
        parse_reports(&text, EX_NS, EX_MARKER, &EX_CLAIMS)?;
        pins()?;
        return Ok(());
    }
    if stage == Stage::Conservation {
        parse_reports(&text, FC_NS, FC_MARKER, &FC_CLAIMS)?;
        pins()?;
        return Ok(());
    }
    if stage == Stage::Deviation {
        parse_reports(&text, DV_NS, DV_MARKER, &DV_CLAIMS)?;
        pins()?;
        return Ok(());
    }
    if stage == Stage::Geodesics {
        parse_reports(&text, GE_NS, GE_MARKER, &GE_CLAIMS)?;
        pins()?;
        return Ok(());
    }
    if stage == Stage::Curvature {
        parse_reports(&text, CU_NS, CU_MARKER, &CU_CLAIMS)?;
        pins()?;
        return Ok(());
    }
    if stage == Stage::Sphere {
        parse_reports(&text, "SignalY.PhysicsLoopTransport", SP_MARKER, &SP_GEOMETRY)?;
        parse_reports(&text, SP_NS, SP_MARKER, &SP_CLAIMS)?;
        pins()?;
        return Ok(());
    }
    if stage.side_branch() {
        parse_reports(&text, MOM_NS, MOM_MARKER, &MOM_CLAIMS)?;
        if stage.index() >= Stage::Energy.index() {
            parse_reports(&text, EN_NS, EN_MARKER, &EN_CLAIMS)?;
        }
        if stage.index() >= Stage::Equilibrium.index() {
            parse_reports(&text, EQ_NS, EQ_MARKER, &EQ_CLAIMS)?;
        }
        if stage.index() >= Stage::Torque.index() {
            parse_reports(&text, TQ_NS, TQ_MARKER, &TQ_CLAIMS)?;
        }
        if stage.index() >= Stage::Area.index() {
            parse_reports(&text, AR_NS, AR_MARKER, &AR_CLAIMS)?;
        }
        if stage.index() >= Stage::Radial.index() { parse_reports(&text, RD_NS, RD_MARKER, &RD_CLAIMS)?; }
        if stage.index() >= Stage::Gravity.index() { parse_reports(&text, GR_NS, GR_MARKER, &GR_CLAIMS)?; }
        if stage == Stage::Orbit { parse_reports(&text, OR_NS, OR_MARKER, &OR_CLAIMS)?; }
        pins()?;
        return Ok(());
    }
    parse_reports(&text, NAMESPACE, MARKER, &CLAIMS)?;
    if stage != Stage::Relative { parse_reports(&text, ROT_NS, ROT_MARKER, &ROT_CLAIMS)?; }
    if matches!(stage, Stage::Minkowski | Stage::Causal | Stage::Clock) { parse_reports(&text, MINK_NS, MINK_MARKER, &MINK_CLAIMS)?; }
    if matches!(stage, Stage::Causal | Stage::Clock) { parse_reports(&text, CHAIN_NS, CHAIN_MARKER, &CHAIN_CLAIMS)?; }
    if stage == Stage::Clock { parse_reports(&text, CLOCK_NS, CLOCK_MARKER, &CLOCK_CLAIMS)?; }
    pins()?;
    if let Some(setup) = setup { setup.verify(&lane)?; }
    Ok(())
}

fn paint_field(field:&FieldEditor, out:&mut impl Write, w:u16, rows:u16) -> io::Result<()> {

    line(out,0,0,w,"CHAPTER 8.12 / COMPARE TWO LOCAL FIELD RECORDS",VIOLET,TOP)?;
    line(out,0,2,w,"HELD  Same flat metric at origin; coupling = 1; coordinates (t,x,y,z).",CYAN,BASE)?;
    line(out,0,4,w,"INPUT  Five exact numbers: Lambda value, d_t, d_x, d_y, d_z.",INK,BASE)?;
    line(out,0,5,w,"       Separate by spaces. Integers or fractions; e.g. 0 1/2 -1 3 0",DIM,BASE)?;
    for (i,row) in field.rows.iter().enumerate() {
        let mark=if i==field.selected { ">" } else { " " };
        let label=if i==0 { "A" } else { "B" };
        line(out,0,7+i as u16,w,&format!("{mark} {label}   {row}"),
            if i==field.selected { CYAN } else { INK },BASE)?;
    }
    if field.worker.is_some() {
        line(out,0,10,w,"CHECKING / Lean is checking the four exact components.",GOLD,BASE)?;
    } else {
        match &field.result {
            Some(Ok(d)) => {
                line(out,0,10,w,"PROVED / EXACT CUSTOM PAIR",CYAN,BASE)?;
                line(out,0,11,w,&format!("RESULT  Divergence B - A (lower index) = {}",render_delta(*d)),INK,BASE)?;
            }
            Some(Err(e)) => {
                for (i,r) in wrap(e,w as usize).into_iter().take(4).enumerate() {
                    line(out,0,10+i as u16,w,&r,GOLD,BASE)?;
                }
            }
            None => line(out,0,10,w,"NO RECEIPT / Enter checks these exact records.",DIM,BASE)?,
        }
    }
    line(out,0,15,w,"RESIDUE  Equal local records can come from different whole fields.",DIM,BASE)?;
    line(out,0,rows.saturating_sub(1),w,"Tab: A/B | Backspace: edit | Delete: clear row | Enter: check | Esc: leave",CYAN,BASE)
}

pub(super) fn paint(route: &Route, out: &mut impl Write, w: u16, rows: u16) -> io::Result<()> {
    let stage = route.stage;
    let check = route.check();
    if stage == Stage::Conservation && route.field.open && route.blocked().is_none()
        && matches!(check, Check::Proved) { return paint_field(&route.field,out,w,rows); }
    line(out, 0, 0, w, stage.title(), VIOLET, TOP)?;
    line(out, w-17, 0, 17, "[ R: Run all ]", CYAN, ACTIVE)?;
    line(out, 0, 1, w, "01 RELATIVE | 02 ROTATING | 03 MINKOWSKI | 04 CAUSAL | 05 CLOCK", DIM, BASE)?;
    line(out, w-15, 1, 15, "[ B: Momentum ]", CYAN, ACTIVE)?;
    let (banner, color) = route.blocked().map_or_else(|| check.banner(stage), |reason| (reason, GOLD));
    line(out, 0, 2, w, banner, color, BASE)?;
    line(out, 0, 3, w, &route.replay_label(), CYAN, BASE)?;
    if matches!(stage, Stage::Momentum | Stage::Energy) {
        let label = if stage == Stage::Energy { "[ E: Momentum ]" } else { "[ E: Energy ]" };
        line(out, w-15, 3, 15, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Energy | Stage::Equilibrium) {
        let label = if stage == Stage::Energy { "[ U: Equilibrium ]" } else { "[ U: Energy ]" };
        line(out, w-35, 3, 19, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Equilibrium | Stage::Torque) {
        let label = if stage == Stage::Torque { "[ T: Return ]" } else { "[ T: Torque ]" };
        line(out, w-15, 3, 15, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Torque | Stage::Area) {
        let label = if stage == Stage::Area { "[ A: Torque ]" } else { "[ A: Swept area ]" };
        line(out, w-35, 3, 19, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Area | Stage::Radial) {
        let label = if stage == Stage::Radial { "[ D: Area ]" } else { "[ D: Radial ]" };
        line(out, w-15, 3, 15, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Radial | Stage::Gravity) {
        let label = if stage == Stage::Gravity { "[ G: Radial ]" } else { "[ G: Gravity ]" };
        line(out, w-35, 3, 19, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Gravity | Stage::Orbit) {
        let label = if stage == Stage::Orbit { "[ O: Gravity ]" } else { "[ O: Orbit ]" };
        line(out, w-15, 3, 15, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Orbit | Stage::Sphere) {
        let label = if stage == Stage::Sphere { "[ L: Orbit ]" } else { "[ L: Sphere loop ]" };
        line(out, w-35, 3, 19, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Sphere | Stage::Curvature) {
        let label = if stage == Stage::Curvature { "[ C: Sphere ]" } else { "[ C: Curvature ]" };
        line(out, w-17, 3, 17, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Curvature | Stage::Geodesics) {
        let label = if stage == Stage::Geodesics { "[ N: Curvature ]" } else { "[ N: Two paths ]" };
        line(out, w-35, 3, 18, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Geodesics | Stage::Deviation) {
        let label = if stage == Stage::Deviation { "[ V: Two paths ]" } else { "[ V: Deviation ]" };
        line(out, w-17, 3, 17, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Deviation | Stage::Conservation) {
        let label = if stage == Stage::Conservation { "[ J: Deviation ]" } else { "[ J: Field jets ]" };
        line(out, w-35, 3, 18, label, CYAN, ACTIVE)?;
    }
    if matches!(stage, Stage::Conservation | Stage::Expansion) {
        let label = if stage == Stage::Expansion { "[ X: Field jets ]" } else { "[ X: Expansion ]" };
        line(out, w-17, 3, 17, label, CYAN, ACTIVE)?;
    }
    if stage == Stage::Relative {
        line(out, 0, 4, w, "AFFINE   A(t)=t, B(t)=t+2. Hold the same signed difference B-A=2.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    t=0: (A,B)=(0,2).  t=1: (A,B)=(1,3).  vA=vB=1; relative rate=0.", INK, BASE)?;
        line(out, 0, 6, w, "RESIDUE  One instant alone does not establish velocity.", INK, BASE)?;
        line(out, 0, 8, w, "Model: supplied real time, differentiable trajectories; no measurement claimed.", DIM, BASE)?;
        line(out, 0, 9, w, "PDF section 8.1 | PhysicsRelationalKinematics.lean", DIM, BASE)?;
    } else if stage == Stage::Rotating {
        line(out, 0, 4, w, "AFFINE   Same A(t), B(t) on the first axis. Lift B-A=2 to (2,0).", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Frame angle 0 -> pi/2: (2,0) -> (0,2); squared length stays 4.", INK, BASE)?;
        line(out, 0, 6, w, "VELOCITY Q*r'=0. With theta=t, Q'*r=(0,2) at the start.", INK, BASE)?;
        line(out, 0, 7, w, "RESIDUE  Length alone cannot distinguish these two directions.", INK, BASE)?;
        line(out, 0, 9, w, "PDF section 8.2 | PhysicsRotatingFrames.lean | supplied rotating coordinates", DIM, BASE)?;
    } else if stage == Stage::Minkowski {
        line(out, 0, 4, w, "AFFINE   Same A(t), B(t), angle 0. Supply equal ct and append z=0.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    (ct,x,y,z) difference: (0,2,0,0) -> (-3/2,5/2,0,0).", INK, BASE)?;
        line(out, 0, 6, w, "METRIC   (+,-,-,-): signed interval -4 on both sides; spatial square was +4.", INK, BASE)?;
        line(out, 0, 7, w, "RECOVER  Keep the inverse boost; recovering each event also needs the offset.", INK, BASE)?;
        line(out, 0, 8, w, "RESIDUE  Zero interval need not be a zero difference or fix its orientation.", INK, BASE)?;
        line(out, 0, 9, w, "PDF section 8.3 | PhysicsLorentzIntervals.lean | supplied metric, no measurement", DIM, BASE)?;
    } else if stage == Stage::Causal {
        line(out, 0, 4, w, "AFFINE   The old spacelike pair stays pinned; begin a separate timelike branch.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    A=(0,0), B=(2,0) in (ct,x). Each step has dt=1 and |dx| < 1.", INK, BASE)?;
        line(out, 0, 6, w, "ROUTE A  (0,0) -> (1,0)   -> (2,0)", INK, BASE)?;
        line(out, 0, 7, w, "ROUTE B  (0,0) -> (1,1/2) -> (2,0)", INK, BASE)?;
        line(out, 0, 8, w, "RESIDUE  Same endpoint sum (2,0); the middle event is distinct.", INK, BASE)?;
        line(out, 0, 9, w, "PDF section 8.4 | PhysicsCausalChains.lean | future orientation supplied", DIM, BASE)?;
    } else if stage == Stage::Expansion {
        line(out, 0, 4, w, "AFFINE   Hold the comoving endpoints A=0 and B=1. The locked r=B-A=+1.", INK, BASE)?;
        line(out, 0, 5, w, "MODEL    On a spatially flat slice with scale a>0, physical displacement = a*r.", INK, BASE)?;
        if matches!(check, Check::Proved) && route.blocked().is_none() {
            let (slice, a, p, drawing) = if route.expansion_later {
                ("LATER", "2", "2", "A o--------------------o B")
            } else {
                ("EARLIER", "1", "1", "A o----------o B")
            };
            line(out, 0, 7, w, &format!("{slice}  Scale a={a}; physical displacement +{p}, distance {p}."), CYAN, BASE)?;
            line(out, 0, 8, w, drawing, CYAN, BASE)?;
            line(out, 0, 9, w, &format!("RECOVER  Signed displacement / scale = +{p}/{a} = +1."), INK, BASE)?;
            line(out, 0, 10, w, "RESIDUE  At scale 2, distance 2 fits r=+1 and r=-1.", INK, BASE)?;
            line(out, 0, 11, w, "         Without scale, physical +2 can also come from scale 1 and r=+2.", INK, BASE)?;
            line(out, 0, 12, w, "         Scale 0 collapses all displacements; there is no inverse.", DIM, BASE)?;
        } else {
            line(out, 0, 9, w, "Slice results unavailable until the live checks pass.", GOLD, BASE)?;
        }
        line(out, 0, 14, w, "PDF section 8.12 | PhysicsComovingExpansion.lean | supplied scale, not a measurement", DIM, BASE)?;
    } else if stage == Stage::Conservation {
        line(out, 0, 4, w, "AFFINE   New model: same flat metric at origin; Einstein tensor=0, coupling=1.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Each field equation matches values and first derivatives.", INK, BASE)?;
        line(out, 0, 6, w, "INPUT    Both have Lambda=0 and T=0 at the origin; their derivatives differ.", INK, BASE)?;
        if matches!(check, Check::Proved) && route.blocked().is_none() {
            let (kind, gradient, d00, div) = if route.conservation_varying {
                ("VARYING | Lambda=t", "(1,0,0,0)", "1", "(1,0,0,0)")
            } else { ("CONSTANT | Lambda=0", "(0,0,0,0)", "0", "(0,0,0,0)") };
            line(out, 0, 7, w, kind, CYAN, BASE)?;
            line(out, 0, 8, w, &format!("GRADIENT (d_t,d_x,d_y,d_z) Lambda = {gradient}"), INK, BASE)?;
            line(out, 0, 9, w, &format!("JET      Time derivative of T_00 = {d00}"), INK, BASE)?;
            line(out, 0, 10, w, &format!("RESULT   Divergence of T (lower index) = {div}"), CYAN, BASE)?;
            line(out, 0, 11, w, "RESIDUE  Equal values at one point do not fix the divergence.", INK, BASE)?;
        } else {
            line(out, 0, 9, w, "Comparison unavailable until the live checks pass.", GOLD, BASE)?;
        }
        line(out, 0, 13, w, "PDF section 8.12 | local identity under supplied field/geometry conditions", DIM, BASE)?;
    } else if stage == Stage::Deviation {
        line(out, 0, 4, w, "AFFINE   Same meridian family. At s=0, t=pi/2, the point is (0,1,0).", INK, BASE)?;
        line(out, 0, 5, w, "VARIATION   Change initial angle slightly: eta=(0,0,1), not the finite chord.", INK, BASE)?;
        if matches!(check, Check::Proved) && route.blocked().is_none() {
            line(out, 0, 6, w, "RATE     Covariant time derivative of eta is (0,0,0) here.", INK, BASE)?;
            let (sep, curve) = if route.deviation_curvature { (DIM, CYAN) } else { (CYAN, DIM) };
            line(out, 0, 7, w, "LEFT     Differentiate the separation rate: D_t^2 eta = (0,0,-1).", sep, BASE)?;
            line(out, 0, 8, w, "RIGHT    Compute curvature independently: R(u,eta)u = (0,0,-1).", curve, BASE)?;
            line(out, 0, 9, w, "TERMS    Time after angle: (0,0,-1); angle after time: (0,0,0).", curve, BASE)?;
            line(out, 0, 10, w, "BRACKET  Parameter directions commute, so the correction term is zero.", curve, BASE)?;
            line(out, 0, 11, w, "RESIDUE  Zero rate at one instant does not establish constant separation.", INK, BASE)?;
        } else {
            line(out, 0, 9, w, "Comparison unavailable until the live checks pass.", GOLD, BASE)?;
        }
        line(out, 0, 13, w, "PDF section 8.11 | a regular point of the unit-sphere chart", DIM, BASE)?;
    } else if stage == Stage::Geodesics {
        line(out, 0, 4, w, "AFFINE   Same sphere and elapsed time; A is the X->Y arc, B starts toward Z.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Unit speed on both paths. Ambient acceleration is inward, -p.", INK, BASE)?;
        line(out, 0, 6, w, "PROJECT  Tangent acceleration is (0,0,0) for each path at every time.", INK, BASE)?;
        if matches!(check, Check::Proved) && route.blocked().is_none() {
            let (time, a, b, gap) = if route.geodesics_at_end {
                ("QUARTER TURN | t=pi/2", "(0,1,0)", "(0,0,1)", "(0,-1,1)")
            } else { ("START | t=0", "(1,0,0)", "(1,0,0)", "(0,0,0)") };
            line(out, 0, 7, w, time, CYAN, BASE)?;
            line(out, 0, 8, w, &format!("PATH A   {a}"), INK, BASE)?;
            line(out, 0, 9, w, &format!("PATH B   {b}"), INK, BASE)?;
            line(out, 0, 10, w, &format!("CHORD    B-A = {gap} (ambient coordinates)"), CYAN, BASE)?;
            line(out, 0, 11, w, "RESIDUE  Zero tangent acceleration does not lock the gap between paths.", INK, BASE)?;
        } else {
            line(out, 0, 9, w, "Comparison unavailable until the live checks pass.", GOLD, BASE)?;
        }
        line(out, 0, 13, w, "PDF section 8.11 | chord is not a geodesic distance or a deviation vector", DIM, BASE)?;
    } else if stage == Stage::Curvature {
        line(out, 0, 4, w, "AFFINE   New plane example. Hold point (1,1) and field v(x,y)=(y,0).", INK, BASE)?;
        line(out, 0, 5, w, "DIRECTIONS   X=(1,0), Y=(0,x); their change in order gives [X,Y]=(0,1).", INK, BASE)?;
        if matches!(check, Check::Proved) && route.blocked().is_none() {
            let (model, xy, diff, bracket, corrected) = if route.momentum_at_end {
                ("k=1 / CURVED CONNECTION", "(1,2)", "(1,2)", "(1,1)", "(0,1)")
            } else {
                ("k=0 / FLAT CONNECTION", "(1,0)", "(1,0)", "(1,0)", "(0,0)")
            };
            line(out, 0, 6, w, model, CYAN, BASE)?;
            line(out, 0, 7, w, &format!("ORDER 1       nabla_X(nabla_Y v) = {xy}"), INK, BASE)?;
            line(out, 0, 8, w, "ORDER 2       nabla_Y(nabla_X v) = (0,0)", INK, BASE)?;
            line(out, 0, 9, w, &format!("UNCORRECTED   Order 1 minus order 2 = {diff}"), INK, BASE)?;
            line(out, 0, 10, w, &format!("SUBTRACT      nabla_[X,Y] v = {bracket}"), INK, BASE)?;
            line(out, 0, 11, w, &format!("CURVATURE     {diff} - {bracket} = {corrected}"), CYAN, BASE)?;
            line(out, 0, 12, w, "RESIDUE       The raw difference alone can make a flat connection look curved.", INK, BASE)?;
        } else {
            line(out, 0, 9, w, "Comparison unavailable until the live checks pass.", GOLD, BASE)?;
        }
        line(out, 0, 13, w, "PDF section 8.10 | explicit rank-two bundle over a plane", DIM, BASE)?;
    } else if stage == Stage::Sphere {
        line(out, 0, 4, w, "AFFINE   New unit-sphere model. Keep the same ordered sites X -> Y -> Z -> X.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Each great-circle edge keeps the vector tangent and of length 1.", INK, BASE)?;
        if matches!(check, Check::Proved) && route.blocked().is_none() {
            let trace = [
                "0/3 START   X=(1,0,0)   tangent=(0,1,0)",
                "1/3 X->Y    Y=(0,1,0)   tangent=(-1,0,0)",
                "2/3 Y->Z    Z=(0,0,1)   tangent=(-1,0,0)",
                "3/3 Z->X    X=(1,0,0)   tangent=(0,0,1)",
            ];
            for (i, text) in trace.iter().enumerate() {
                let color = if i == route.sphere_step { CYAN } else { DIM };
                line(out, 0, 6+i as u16, w, text, color, BASE)?;
            }
            line(out, 0, 10, w, &format!("POSITION {}/3 | Right: follow edge; Left: apply its inverse.", route.sphere_step), CYAN, BASE)?;
            line(out, 0, 11, w, "RESIDUE  Same site and length, different vector. Reverse all 3 to recover.", INK, BASE)?;
        } else {
            line(out, 0, 10, w, "Trace unavailable until the live checks pass.", GOLD, BASE)?;
        }
        line(out, 0, 12, w, "PDF section 8.10 | ordered transport on a unit sphere, not spacetime", DIM, BASE)?;
    } else if stage == Stage::Orbit {
        line(out, 0, 4, w, "AFFINE   Same gravity parameters: G=mA=mB=1, reduced mass=1/2.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    With |J|=1, Ueff=1/rho^2 - 1/rho; unique minimum at rho=2.", INK, BASE)?;
        line(out, 0, 6, w, "ENERGY   rho=1: 0; rho=2: -1/4; rho=4: -3/16.", INK, BASE)?;
        line(out, 0, 7, w, "BALANCE Angular speed 1/2 at rho=2 gives inward acceleration 1/2.", INK, BASE)?;
        let (start, half) = if route.momentum_at_end { (DIM, CYAN) } else { (CYAN, DIM) };
        line(out, 0, 8, w, "START    t=0:       B-A=(2,0,0),  radius=2.", start, BASE)?;
        line(out, 0, 9, w, "HALF     t=2*pi:    B-A=(-2,0,0), radius=2.", half, BASE)?;
        line(out, 0, 10, w, "RESIDUE  Same radius does not recover the direction or phase.", INK, BASE)?;
        line(out, 0, 12, w, "PDF section 8.9 | matching velocity supplied; not arbitrary initial data", DIM, BASE)?;
    } else if stage == Stage::Gravity {
        line(out, 0, 4, w, "AFFINE   r=B-A on one axis. New potential: U=-G*mA*mB/|r|.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Two snapshots, not one path: A=0 in both; G=mA=mB=1.", INK, BASE)?;
        let (near, far) = if route.momentum_at_end { (DIM, CYAN) } else { (CYAN, DIM) };
        line(out, 0, 7, w, "NEAR     B=1: signed relative acceleration -2.", near, BASE)?;
        line(out, 0, 8, w, "FAR      B=2: signed relative acceleration -1/2.", far, BASE)?;
        line(out, 0, 9, w, "SCALE    Same mass factor, twice the gap, one quarter of the magnitude.", INK, BASE)?;
        line(out, 0, 10, w, "RESIDUE  B=-1 gives +2: magnitude alone does not recover direction.", INK, BASE)?;
        line(out, 0, 11, w, "DOMAIN   B=A: the law requires nonzero separation. No value at collision.", INK, BASE)?;
        line(out, 0, 12, w, "PDF section 8.9 | supplied Newtonian law; no measured trajectory", DIM, BASE)?;
    } else if stage == Stage::Radial {
        line(out, 0, 4, w, "AFFINE   Keep the same turning displacement r; write rho=||r||.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    For rho>0, grad U=(U'(rho)/rho)*r. The relative force is -grad U.", INK, BASE)?;
        let (off, zero) = if route.momentum_at_end { (DIM, CYAN) } else { (CYAN, DIM) };
        line(out, 0, 7, w, "ORBIT    U=rho^2/2 on the earlier unit circle: grad U=r, force=-r, torque=0.", off, BASE)?;
        line(out, 0, 8, w, "ORIGIN   Separate test, not a point on that orbit. Division by rho is unavailable.", zero, BASE)?;
        line(out, 0, 9, w, "SMOOTH   U=rho^2/2 has derivative 0 at r=0.", zero, BASE)?;
        line(out, 0, 10, w, "CUSP     U=rho is not differentiable at r=0.", zero, BASE)?;
        line(out, 0, 12, w, "PDF section 8.8 | use a separate derivative witness at zero distance", DIM, BASE)?;
    } else if stage == Stage::Area {
        line(out, 0, 4, w, "AFFINE   New planar path: r=(cos t,sin t,0), mu=1. The unit gap turns.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Inward acceleration -r gives torque 0 while J=(0,0,1) stays fixed.", INK, BASE)?;
        line(out, 0, 6, w, "AREA     Signed rate = Jz/(2*mu) = 1/2. Swapping chart axes gives -1/2.", INK, BASE)?;
        let (left, right) = if route.momentum_at_end { (DIM, CYAN) } else { (CYAN, DIM) };
        line(out, 0, 8, w, "ARC 1    t=0    -> pi/2     r: (1,0,0) -> (0,1,0)      area = pi/4", left, BASE)?;
        line(out, 0, 9, w, "ARC 2    t=pi/2 -> pi       r: (0,1,0) -> (-1,0,0)     area = pi/4", right, BASE)?;
        line(out, 0, 10, w, "RESIDUE  Same signed area does not identify the arc; sign needs an oriented chart.", INK, BASE)?;
        line(out, 0, 12, w, "PDF section 8.8 | oriented chart and reduced mass supplied | signed area", DIM, BASE)?;
    } else if stage == Stage::Torque {
        line(out, 0, 4, w, "AFFINE   New 3D instant: A=(0,0,0), B=(1,0,0). Keep r=B-A=(1,0,0).", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Apply +g at A and -g at B. Net force is zero in both cases.", INK, BASE)?;
        line(out, 0, 6, w, "TORQUE   A x g + B x (-g) = -(r x g). Shifting both points changes neither.", INK, BASE)?;
        line(out, 0, 7, w, "RESIDUE  Net force alone cannot tell whether the torque is zero.", INK, BASE)?;
        let (left, right) = if route.momentum_at_end { (DIM, CYAN) } else { (CYAN, DIM) };
        line(out, 0, 9, w, "PARALLEL      A ->-----<- B     g=(1,0,0)   torque=(0,0,0)", left, BASE)?;
        line(out, 0, 10, w, "PERPENDICULAR A ^-------v B     g=(0,1,0)   torque=(0,0,-1)", right, BASE)?;
        line(out, 0, 12, w, "PDF section 8.8 | supplied forces at an instant, not a measured trajectory", DIM, BASE)?;
    } else if stage == Stage::Equilibrium {
        line(out, 0, 4, w, "AFFINE   New initial state: r(0)=v(0)=0, reduced mass 1. Compare two force laws.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Zero force at the initial r admits rest. Uniqueness selects it.", INK, BASE)?;
        line(out, 0, 6, w, "LAW      mu*r''=-g(r). With g=0 everywhere, the gap is uniquely fixed.", INK, BASE)?;
        line(out, 0, 7, w, "RESIDUE  With g(r)=-12*sqrt(r), rest and r=t^4 both fit the same start.", INK, BASE)?;
        line(out, 0, 9, w, "TIME       ZERO FIELD       ROOT LAW: REST     ROOT LAW: MOVING", DIM, BASE)?;
        let (start, end) = if route.momentum_at_end { (DIM, CYAN) } else { (CYAN, DIM) };
        line(out, 0, 10, w, "t=0        r=0              r=0                r=0", start, BASE)?;
        line(out, 0, 11, w, "t=1        r=0              r=0                r=1", end, BASE)?;
        line(out, 0, 12, w, "Earlier pair stays pinned: energy 2 -> 2 while its gap changes 2 -> 1.", DIM, BASE)?;
    } else if stage == Stage::Energy {
        line(out, 0, 4, w, "AFFINE   Same pair: r=B-A=2-t^2. Same forces, center and velocity.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    U0=r; U1=r+t. Both have spatial slope 1; only U1 adds time.", INK, BASE)?;
        line(out, 0, 6, w, "BALANCE  K=t^2. Kinetic rate +2t cancels the spatial potential rate -2t.", INK, BASE)?;
        line(out, 0, 7, w, "RESIDUE  Force alone misses the additive time reference. No extra work inferred.", INK, BASE)?;
        line(out, 0, 9, w, "TIME     GAP       K     U0   K+U0       U1   K+U1", DIM, BASE)?;
        let (start, end) = if route.momentum_at_end { (DIM, CYAN) } else { (CYAN, DIM) };
        line(out, 0, 10, w, "t=0      r=2       0      2      2        2      2", start, BASE)?;
        line(out, 0, 11, w, "t=1      r=1       1      1      2        2      3", end, BASE)?;
        line(out, 0, 12, w, "PDF section 8.7 | Lean: d(K+U0)/dt=0, d(K+U1)/dt=1", DIM, BASE)?;
    } else if stage == Stage::Momentum {
        line(out, 0, 4, w, "AFFINE   New Newtonian pair. r = B-A; center C = 1 on the same spatial line.", INK, BASE)?;
        line(out, 0, 5, w, "EXACT    Unit masses, supplied forces +1 and -1. P = vA+vB = 0 for all t.", INK, BASE)?;
        line(out, 0, 6, w, "MODEL    A=t^2/2; B=2-t^2/2. Center acceleration 0; relative acceleration -2.", INK, BASE)?;
        line(out, 0, 7, w, "RESIDUE  P=0 alone does not fix r. Keep C and r to recover A=C-r/2, B=C+r/2.", INK, BASE)?;
        line(out, 0, 9, w, "x          0      1/2      1      3/2      2", DIM, BASE)?;
        let (start, end) = if route.momentum_at_end { (DIM, CYAN) } else { (CYAN, DIM) };
        line(out, 0, 10, w, "t=0        A---------------C---------------B    P=0, r=2", start, BASE)?;
        line(out, 0, 11, w, "t=1                A-------C-------B            P=0, r=1", end, BASE)?;
        line(out, 0, 12, w, "PDF section 8.6 | PhysicsTwoBodyMomentum.lean | not derived from the clock", DIM, BASE)?;
    } else {
        line(out, 0, 4, w, "AFFINE   Same timelike branch: departure (0,0), arrival (2,0), c=1.", INK, BASE)?;
        line(out, 0, 5, w, "ROUTE A  Via (1,0):    two stationary legs; proper time 2.", INK, BASE)?;
        line(out, 0, 6, w, "ROUTE B  Via (1,1/2):  out-and-back legs; proper time sqrt(3).", INK, BASE)?;
        line(out, 0, 7, w, "EXACT    Sum each route's leg times; the checked boost preserves both totals.", INK, BASE)?;
        line(out, 0, 8, w, "RESIDUE  Matching endpoints do not select a clock reading.", INK, BASE)?;
        line(out, 0, 9, w, "PDF section 8.5 | PhysicsProperTime.lean | inertial legs assumed", DIM, BASE)?;
    }
    if let Check::Stopped(e) = check {
        let first = if stage.side_branch() { 14 } else { 11 };
        for (i, row) in wrap(e, w as usize).into_iter()
            .take(rows.saturating_sub(first + 2) as usize).enumerate() {
            line(out, 0, first + i as u16, w, &row, GOLD, BASE)?;
        }
    }
    let keys = if stage == Stage::Expansion {
        "B: main | X: field jets | Left/Right: earlier/later slice | Enter: recheck"
    } else if stage == Stage::Conservation {
        "B: main | J: deviation | X: expansion | Left/Right: presets | I: custom pair | Enter: recheck"
    } else if stage == Stage::Deviation {
        "B: main | V: two paths | J: field | Left/Right: separation/curve | Enter: recheck"
    } else if stage == Stage::Geodesics {
        "B: main | N: curvature | V: deviation | Left/Right: start/quarter | Enter: recheck"
    } else if stage == Stage::Curvature {
        "B: main | C: sphere | N: two paths | Left/Right: flat/curved | Enter: recheck"
    } else if stage == Stage::Sphere {
        "B: main | L: orbit | C: curvature | Left/Right: reverse/forward | Enter: recheck"
    } else if stage == Stage::Orbit {
        "B: main | O: gravity | L: sphere | Left/Right: start/half turn | Enter: recheck"
    } else if stage == Stage::Gravity {
        "B: main | G: radial | O: orbit | Left/Right: near/far | Enter: recheck"
    } else if stage == Stage::Radial {
        "B: main | D: area | G: gravity | Left/Right: orbit/origin | Enter: recheck"
    } else if stage == Stage::Area {
        "B: main | A: torque | D: radial | Left/Right: arc | Enter: recheck | Esc: close"
    } else if stage == Stage::Torque {
        "B: main | T: equilibrium | A: area | Left/Right: force direction | Enter: recheck"
    } else if stage == Stage::Equilibrium {
        "B: main | U: energy | T: torque | Left/Right: snapshot | Enter: recheck | Esc: close"
    } else if stage == Stage::Energy {
        "B: main | U: equilibrium | E: momentum | Left/Right: snapshot | Enter: recheck"
    } else if stage.side_branch() {
        "B: main | E: energy/momentum | Left/Right: snapshot | Enter: recheck | Esc: close"
    } else { "R: run all | B: momentum | Left/Right: tabs | Enter: recheck | Esc: pause/close" };
    line(out, 0, rows-2, w, keys, CYAN, BASE)?;
    out.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn report() -> String {
        let mut text = CLAIMS.iter().map(|c|
            format!("'{NAMESPACE}.{c}' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"))
            .collect::<String>();
        text.push_str(MARKER);
        text
    }

    #[test]
    fn chapter8_report_needs_every_allowed_live_receipt() {
        let raw = report();
        let parse = |s: &str| parse_reports(s, NAMESPACE, MARKER, &CLAIMS);
        assert!(parse(&raw).is_ok());
        assert!(parse(&raw.replace(MARKER, "")).is_err());
        assert!(parse(&raw.replace("Quot.sound", "sorryAx")).is_err());
        assert!(parse(&raw.replace("Quot.sound", "undeclaredAxiom")).is_err());
        assert!(parse(&raw.replace(".held_gap'", ".other'")).is_err());
        assert!(parse(&format!("{raw}\nwarning: untrusted result")).is_err());
    }

    #[test]
    fn chapter8_rotating_cannot_run_without_the_source_move() {
        let mut route = Route::new();
        route.select(Stage::Rotating);
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        let mut frame = Vec::new();
        paint(&route, &mut frame, 100, 25).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("FIRST CHECK"));
        assert!(!frame.contains("PROVED"));
    }

    #[test]
    fn chapter8_minkowski_needs_the_rotating_receipt() {
        let mut route = Route::new();
        route.checks[0] = Check::Proved;
        route.select(Stage::Minkowski);
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        let mut frame = Vec::new();
        paint(&route, &mut frame, 100, 25).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("FIRST CHECK THE §8.2"));
        assert!(!frame.contains("PROVED"));
    }

    #[test]
    fn chapter8_causal_waits_for_minkowski() {
        let mut route = Route::new();
        route.checks[0] = Check::Proved;
        route.checks[1] = Check::Proved;
        route.select(Stage::Causal);
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        let mut frame = Vec::new();
        paint(&route, &mut frame, 100, 25).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("FIRST CHECK THE §8.3"));
        assert!(!frame.contains("PROVED"));
    }

    #[test]
    fn chapter8_clock_waits_for_the_ordered_legs() {
        let mut route = Route::new();
        for c in &mut route.checks[..3] { *c = Check::Proved; }
        route.select(Stage::Clock);
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        let mut frame = Vec::new();
        paint(&route, &mut frame, 100, 25).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("FIRST CHECK THE §8.4 ORDERED LEGS"));
        assert!(!frame.contains("PROVED"));
    }

    #[test]
    fn chapter8_auto_stops_before_later_scripts_after_a_failed_gate() {
        let mut route = Route::new();
        route.checks[0] = Check::Proved;
        route.stage = Stage::Rotating;
        route.replay = Replay::Running;
        let (tx, rx) = mpsc::channel();
        route.checks[1] = Check::Checking(rx);
        route.navigate(true);
        assert_eq!(route.stage, Stage::Rotating);
        tx.send(Err("changed source pin in rotation".into())).unwrap();
        assert!(route.poll());
        assert_eq!(route.replay, Replay::Failed(Stage::Rotating));
        assert_eq!(route.stage, Stage::Rotating);
        assert!(matches!(route.check(), Check::Stopped(_)));
        assert!(route.checks[2..].iter().all(|c| matches!(c, Check::Ready)));
    }

    #[test]
    fn chapter8_auto_pause_does_not_start_the_next_stage() {
        let mut route = Route::new();
        let (tx, rx) = mpsc::channel();
        route.checks[0] = Check::Checking(rx);
        route.run_all();
        assert_eq!(route.replay, Replay::Running);
        route.leave();
        tx.send(Ok(())).unwrap();
        assert!(route.poll());
        assert_eq!(route.replay, Replay::Paused);
        assert_eq!(route.stage, Stage::Relative);
        assert!(matches!(route.check(), Check::Proved));
        assert!(route.checks[1..].iter().all(|c| matches!(c, Check::Ready)));
    }

    #[test]
    fn momentum_is_independent_and_returns_to_the_same_main_tab() {
        let mut route = Route::new();
        route.stage = Stage::Clock;
        route.checks[0] = Check::Stopped("unproved main route".into());
        route.checks[Stage::Momentum.index()] = Check::Proved;
        route.toggle_momentum();
        assert_eq!(route.stage, Stage::Momentum);
        assert!(route.blocked().is_none());
        assert!(matches!(route.check(), Check::Proved));
        route.navigate(true);
        assert!(route.momentum_at_end);
        route.toggle_momentum();
        assert_eq!(route.stage, Stage::Clock);
        assert!(route.blocked().is_some());
        assert!(matches!(route.check(), Check::Ready));
    }

    #[test]
    fn energy_needs_momentum_but_not_the_clock() {
        let mut route = Route::new();
        route.stage = Stage::Energy;
        route.checks[Stage::Momentum.index()] = Check::Stopped("bad momentum input".into());
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        assert!(route.blocked().unwrap().contains("MOMENTUM"));
        route.checks[Stage::Momentum.index()] = Check::Proved;
        assert!(route.blocked().is_none());
        assert!(matches!(route.checks[Stage::Clock.index()], Check::Ready));
    }

    #[test]
    fn equilibrium_needs_the_energy_receipt_but_not_the_clock() {
        let mut route = Route::new();
        route.stage = Stage::Equilibrium;
        route.checks[Stage::Momentum.index()] = Check::Proved;
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        assert!(route.blocked().unwrap().contains("ENERGY COMPARISON"));
        route.checks[Stage::Energy.index()] = Check::Proved;
        assert!(route.blocked().is_none());
        assert!(matches!(route.checks[Stage::Clock.index()], Check::Ready));
    }

    #[test]
    fn torque_waits_for_the_newtonian_sequence_not_the_clock() {
        let mut route = Route::new();
        route.stage = Stage::Torque;
        route.checks[Stage::Momentum.index()] = Check::Proved;
        route.checks[Stage::Energy.index()] = Check::Proved;
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        assert!(route.blocked().unwrap().contains("EQUILIBRIUM COMPARISON"));
        route.checks[Stage::Equilibrium.index()] = Check::Proved;
        assert!(route.blocked().is_none());
        assert!(matches!(route.checks[Stage::Clock.index()], Check::Ready));
    }

    #[test]
    fn swept_area_waits_for_the_torque_receipt() {
        let mut route = Route::new();
        route.stage = Stage::Area;
        route.checks[Stage::Momentum.index()] = Check::Proved;
        route.checks[Stage::Energy.index()] = Check::Proved;
        route.checks[Stage::Equilibrium.index()] = Check::Proved;
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        assert!(route.blocked().unwrap().contains("TORQUE COMPARISON"));
        route.checks[Stage::Torque.index()] = Check::Proved;
        assert!(route.blocked().is_none());
    }

    #[test]
    fn radial_waits_for_the_same_orbit_receipt() {
        let mut route = Route::new();
        route.stage = Stage::Radial;
        for check in &mut route.checks[STAGES.len()..Stage::Area.index()] { *check = Check::Proved; }
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        assert!(route.blocked().unwrap().contains("SWEPT AREA COMPARISON"));
        route.checks[Stage::Area.index()] = Check::Proved;
        assert!(route.blocked().is_none());
    }

    #[test]
    fn gravity_requires_radial_receipt() {
        let mut route = Route::new();
        route.stage = Stage::Gravity;
        for check in &mut route.checks[STAGES.len()..Stage::Radial.index()] { *check = Check::Proved; }
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        assert!(route.blocked().unwrap().contains("RADIAL FORCE"));
        route.checks[Stage::Radial.index()] = Check::Proved;
        assert!(route.blocked().is_none());
    }

    #[test]
    fn orbit_requires_gravity_receipt() {
        let mut route = Route::new();
        route.stage = Stage::Orbit;
        for check in &mut route.checks[STAGES.len()..Stage::Gravity.index()] { *check = Check::Proved; }
        route.recheck();
        assert!(matches!(route.check(), Check::Ready));
        assert!(route.blocked().unwrap().contains("INVERSE-SQUARE LAW"));
        route.checks[Stage::Gravity.index()] = Check::Proved;
        assert!(route.blocked().is_none());
    }

    #[test]
    fn sphere_navigates_only_after_proof_and_clamps_at_the_ends() {
        let mut route = Route::new();
        route.stage = Stage::Sphere;
        for check in &mut route.checks[STAGES.len()..Stage::Orbit.index()] { *check = Check::Proved; }
        route.navigate(true);
        assert_eq!(route.sphere_step, 0);
        assert!(route.blocked().unwrap().contains("CIRCULAR ORBIT"));
        route.checks[Stage::Orbit.index()] = Check::Proved;
        assert!(route.blocked().is_none());
        route.navigate(true);
        assert_eq!(route.sphere_step, 0);
        route.checks[Stage::Sphere.index()] = Check::Proved;
        for expected in [1, 2, 3, 3] {
            route.navigate(true);
            assert_eq!(route.sphere_step, expected);
        }
        for expected in [2, 1, 0, 0] {
            route.navigate(false);
            assert_eq!(route.sphere_step, expected);
        }
    }

    #[test]
    fn curvature_comparison_waits_for_its_live_proof() {
        let mut route = Route::new();
        route.stage = Stage::Curvature;
        for check in &mut route.checks[STAGES.len()..Stage::Sphere.index()] { *check = Check::Proved; }
        route.navigate(true);
        assert!(!route.momentum_at_end);
        assert!(route.blocked().unwrap().contains("SPHERE LOOP"));
        route.checks[Stage::Sphere.index()] = Check::Proved;
        assert!(route.blocked().is_none());
        route.navigate(true);
        assert!(!route.momentum_at_end);
        route.checks[Stage::Curvature.index()] = Check::Proved;
        route.navigate(true);
        assert!(route.momentum_at_end);
        route.navigate(false);
        assert!(!route.momentum_at_end);
    }

    #[test]
    fn geodesics_wait_for_curvature_and_preserve_its_selected_case() {
        let mut route = Route::new();
        route.stage = Stage::Geodesics;
        route.momentum_at_end = true;
        for check in &mut route.checks[STAGES.len()..Stage::Curvature.index()] { *check = Check::Proved; }
        route.navigate(true);
        assert!(!route.geodesics_at_end);
        assert!(route.blocked().unwrap().contains("CURVATURE COMPARISON"));
        route.checks[Stage::Curvature.index()] = Check::Proved;
        assert!(route.blocked().is_none());
        route.checks[Stage::Geodesics.index()] = Check::Proved;
        route.navigate(true);
        assert!(route.geodesics_at_end);
        route.navigate(false);
        assert!(!route.geodesics_at_end);
        assert!(route.momentum_at_end);
    }

    #[test]
    fn deviation_requires_geodesic_receipt_and_preserves_the_chord_view() {
        let mut route = Route::new();
        route.stage = Stage::Deviation;
        route.geodesics_at_end = true;
        for check in &mut route.checks[STAGES.len()..Stage::Geodesics.index()] { *check = Check::Proved; }
        route.navigate(true);
        assert!(!route.deviation_curvature);
        assert!(route.blocked().unwrap().contains("GREAT-CIRCLE PATHS"));
        route.checks[Stage::Geodesics.index()] = Check::Proved;
        assert!(route.blocked().is_none());
        route.checks[Stage::Deviation.index()] = Check::Proved;
        route.navigate(true);
        assert!(route.deviation_curvature);
        route.navigate(false);
        assert!(!route.deviation_curvature);
        assert!(route.geodesics_at_end);
    }

    #[test]
    fn local_conservation_waits_for_the_live_comparison() {
        let mut route = Route::new();
        route.stage = Stage::Conservation;
        route.deviation_curvature = true;
        for check in &mut route.checks[STAGES.len()..Stage::Deviation.index()] { *check = Check::Proved; }
        route.navigate(true);
        assert!(!route.conservation_varying);
        assert!(route.blocked().unwrap().contains("DEVIATION COMPARISON"));
        route.checks[Stage::Deviation.index()] = Check::Proved;
        assert!(route.blocked().is_none());
        route.checks[Stage::Conservation.index()] = Check::Proved;
        route.navigate(true);
        assert!(route.conservation_varying);
        route.navigate(false);
        assert!(!route.conservation_varying);
        assert!(route.deviation_curvature);
    }


    #[test]
    fn field_input_is_exact_and_edit_clears_receipt() {
        let a=parse_field_row("0 1 2 0 0").unwrap();
        let b=parse_field_row("7 1 -1/2 3 0").unwrap();
        assert_eq!(render_delta(field_delta(a,b)),"(0,-5/2,3,0)");
        assert_eq!(render_delta(field_delta(b,a)),"(0,5/2,-3,0)");
        assert_eq!(render_delta(field_delta(a,a)),"(0,0,0,0)");
        for bad in ["0 1 2 3", "0 1/0 2 3 4", "0 10000 2 3 4", "0 #eval 2 3 4"] {
            assert!(parse_field_row(bad).is_err(),"{bad}");
        }
        let mut route=Route::new();
        route.stage=Stage::Conservation;
        assert!(route.field_key(K::Char('i')));
        assert!(!route.field.open);
        route.field.open=true;
        route.field.result=Some(Ok(field_delta(a,b)));
        assert!(route.field_key(K::Char('0')));
        assert!(route.field.result.is_none());
        assert!(route.field_key(K::Enter));
        assert!(matches!(route.field.result,Some(Err(_))));
    }

    #[test]
    #[ignore = "runs a local trust-zero Lean process"]
    fn chapter8_custom_pair_live_lean() {
        let a=parse_field_row("0 1 2 0 0").unwrap();
        let b=parse_field_row("7 1 -1/2 3 0").unwrap();
        assert_eq!(render_delta(live_custom_field(a,b).unwrap()),"(0,-5/2,3,0)");
        assert_eq!(render_delta(live_custom_field(b,a).unwrap()),"(0,5/2,-3,0)");
        assert_eq!(render_delta(live_custom_field(a,a).unwrap()),"(0,0,0,0)");
    }

    #[test]
    fn chapter8_source_pin_rejects_changed_math() {
        assert!(verify_source("a\r\nb\r\n", "a\nb\n", INPUT).is_ok());
        assert!(verify_source("a\nc\n", "a\nb\n", INPUT).is_err());
    }
}

#[cfg(test)]
mod setup_tests {
    use super::*;
    #[test]
    fn lake_setup_requires_unambiguous_paths_and_preserves_equals() {
        let root = if cfg!(windows) { "C:/Lean" } else { "/lean" };
        let body = format!("LEAN_SYSROOT={root}\r\nLEAN_PATH=packages=a\r\nPATH=one=two\r\nUNRELATED=omitted\r\n");
        let env = parse_lake_setup(&body).unwrap();
        assert_eq!(env["LEAN_PATH"], "packages=a");
        assert_eq!(env["PATH"], "one=two");
        assert!(!env.contains_key("UNRELATED"));
        assert!(parse_lake_setup(&(body + "LEAN_PATH=other")).is_err());
        assert!(parse_lake_setup("LEAN_SYSROOT=relative\nLEAN_PATH=a\nPATH=b\n").is_err());
        assert!(parse_lake_setup("LEAN_PATH=packages=a\n").is_err());
    }

    #[test]
    fn failed_shared_setup_cannot_start_a_proof() {
        let slot = SetupSlot::new();
        assert!(slot.set(Err("test setup failure".into())).is_ok());
        assert_eq!(live_check(Stage::Relative, Some(&slot)).unwrap_err(), "test setup failure");
    }
}

#[cfg(test)]
mod expansion_tests {
    use super::*;

    #[test]
    fn expansion_waits_for_route_and_receipt() {
        let mut route = Route::new();
        route.stage = Stage::Expansion;
        assert!(route.blocked().is_some());
        for check in &mut route.checks[STAGES.len()..Stage::Expansion.index()] {
            *check = Check::Proved;
        }
        assert!(route.blocked().is_none());
        route.navigate(true);
        assert!(!route.expansion_later);
        route.checks[Stage::Expansion.index()] = Check::Proved;
        route.navigate(true);
        assert!(route.expansion_later);
        route.navigate(false);
        assert!(!route.expansion_later);
    }

    #[test]
    #[ignore = "requires the local Lean and Mathlib toolchain"]
    fn chapter8_expansion_live_lean() {
        live_check(Stage::Expansion, None).expect("expansion Lean checks");
    }
}
