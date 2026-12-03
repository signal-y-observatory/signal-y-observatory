import SignalY.NiemeierIdentity
namespace SignalY.NiemeierGlue
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
def stepNumer (n : Nat) (m : List (List Int)) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => entry m 0 0 * entry m (i+1) (j+1) - entry m (i+1) 0 * entry m 0 (j+1)))
theorem step_transport (n : Nat) (d p : Int) (m next : List (List Int))
    (hp : entry m 0 0 = p) (hn : p ≠ 0) (hd : d ≠ 0)
    (he : (stepNumer (n+1) m).all (fun r => r.all (fun x => x % d == 0)) = true)
    (hs : (stepNumer (n+1) m).map (List.map (fun x => x/d)) = next) :
    bareiss (n+2) d m = bareiss (n+1) p next := by
  rw [bareiss.eq_3]
  change (if (decide (entry m 0 0 = 0) || decide (d = 0)) = true then none else if (stepNumer (n+1) m).all (fun r => r.all (fun x => x % d == 0)) = true then bareiss (n+1) (entry m 0 0) ((stepNumer (n+1) m).map (List.map (fun x => x/d))) else none) = _
  simp [hp, hn, hd, he, hs]

def eliminationStage0 : List (List Int) := explicitGram
def eliminationStage1 : List (List Int) := [[20,-10,0,-10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-10,19,-10,-1,-1,-10,0,0,0,0,0,2,0,-1,0,-1,-1,2,0,-1,0,-1,-1],[0,-10,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-10,-1,0,19,-1,-10,0,0,0,0,0,2,0,-1,0,-1,-1,2,0,-1,0,-1,-1],[0,-1,0,-1,19,-10,0,0,0,0,0,2,0,-1,0,-1,-1,2,0,-1,0,-1,-1],[0,-10,0,-10,-10,100,0,10,0,10,10,0,0,0,0,0,0,-20,0,10,0,10,10],[0,0,0,0,0,0,20,-10,0,-10,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,10,-10,20,-10,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-10,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,10,-10,0,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,10,0,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0,0],[0,2,0,2,2,0,0,0,0,0,0,16,0,-8,0,2,-8,-4,0,2,0,2,2],[0,0,0,0,0,0,0,0,0,0,0,0,20,-10,0,-10,0,0,0,0,0,0,0],[0,-1,0,-1,-1,0,0,0,0,0,0,-8,-10,19,-10,-1,-1,2,0,-1,0,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,-10,20,0,0,0,0,0,0,0,0],[0,-1,0,-1,-1,0,0,0,0,0,0,2,-10,-1,0,19,-1,2,0,-1,0,-1,-1],[0,-1,0,-1,-1,0,0,0,0,0,0,-8,0,-1,0,-1,19,2,0,-1,0,-1,-1],[0,2,0,2,2,-20,0,0,0,0,0,-4,0,2,0,2,2,16,0,-8,0,2,-8],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,-10,0,-10,0],[0,-1,0,-1,-1,10,0,0,0,0,0,2,0,-1,0,-1,-1,-8,-10,19,-10,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10,20,0,0],[0,-1,0,-1,-1,10,0,0,0,0,0,2,0,-1,0,-1,-1,2,-10,-1,0,19,-1],[0,-1,0,-1,-1,10,0,0,0,0,0,2,0,-1,0,-1,-1,-8,0,-1,0,-1,19]]
theorem eliminationExact0 : (stepNumer 23 eliminationStage0).all (fun r => r.all (fun x => x % 1 == 0)) = true := by decide
theorem eliminationSuccessor0 : (stepNumer 23 eliminationStage0).map (List.map (fun x => x/1)) = eliminationStage1 := by decide
theorem eliminationStep0 : bareiss 24 1 eliminationStage0 = bareiss 23 10 eliminationStage1 := by
  exact step_transport 22 1 10 _ _ (by decide) (by decide) (by decide) eliminationExact0 eliminationSuccessor0
def eliminationStage2 : List (List Int) := [[28,-20,-12,-2,-20,0,0,0,0,0,4,0,-2,0,-2,-2,4,0,-2,0,-2,-2],[-20,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-12,0,28,-2,-20,0,0,0,0,0,4,0,-2,0,-2,-2,4,0,-2,0,-2,-2],[-2,0,-2,38,-20,0,0,0,0,0,4,0,-2,0,-2,-2,4,0,-2,0,-2,-2],[-20,0,-20,-20,200,0,20,0,20,20,0,0,0,0,0,0,-40,0,20,0,20,20],[0,0,0,0,0,40,-20,0,-20,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,20,-20,40,-20,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-20,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,20,-20,0,0,40,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,20,0,0,0,0,40,0,0,0,0,0,0,0,0,0,0,0,0],[4,0,4,4,0,0,0,0,0,0,32,0,-16,0,4,-16,-8,0,4,0,4,4],[0,0,0,0,0,0,0,0,0,0,0,40,-20,0,-20,0,0,0,0,0,0,0],[-2,0,-2,-2,0,0,0,0,0,0,-16,-20,38,-20,-2,-2,4,0,-2,0,-2,-2],[0,0,0,0,0,0,0,0,0,0,0,0,-20,40,0,0,0,0,0,0,0,0],[-2,0,-2,-2,0,0,0,0,0,0,4,-20,-2,0,38,-2,4,0,-2,0,-2,-2],[-2,0,-2,-2,0,0,0,0,0,0,-16,0,-2,0,-2,38,4,0,-2,0,-2,-2],[4,0,4,4,-40,0,0,0,0,0,-8,0,4,0,4,4,32,0,-16,0,4,-16],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40,-20,0,-20,0],[-2,0,-2,-2,20,0,0,0,0,0,4,0,-2,0,-2,-2,-16,-20,38,-20,-2,-2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20,40,0,0],[-2,0,-2,-2,20,0,0,0,0,0,4,0,-2,0,-2,-2,4,-20,-2,0,38,-2],[-2,0,-2,-2,20,0,0,0,0,0,4,0,-2,0,-2,-2,-16,0,-2,0,-2,38]]
theorem eliminationExact1 : (stepNumer 22 eliminationStage1).all (fun r => r.all (fun x => x % 10 == 0)) = true := by decide
theorem eliminationSuccessor1 : (stepNumer 22 eliminationStage1).map (List.map (fun x => x/10)) = eliminationStage2 := by decide
theorem eliminationStep1 : bareiss 23 10 eliminationStage1 = bareiss 22 20 eliminationStage2 := by
  exact step_transport 21 10 20 _ _ (by decide) (by decide) (by decide) eliminationExact1 eliminationSuccessor1
def eliminationStage3 : List (List Int) := [[36,-12,-2,-20,0,0,0,0,0,4,0,-2,0,-2,-2,4,0,-2,0,-2,-2],[-12,32,-4,-40,0,0,0,0,0,8,0,-4,0,-4,-4,8,0,-4,0,-4,-4],[-2,-4,53,-30,0,0,0,0,0,6,0,-3,0,-3,-3,6,0,-3,0,-3,-3],[-20,-40,-30,260,0,28,0,28,28,4,0,-2,0,-2,-2,-52,0,26,0,26,26],[0,0,0,0,56,-28,0,-28,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,28,-28,56,-28,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-28,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,28,-28,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,28,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0],[4,8,6,4,0,0,0,0,0,44,0,-22,0,6,-22,-12,0,6,0,6,6],[0,0,0,0,0,0,0,0,0,0,56,-28,0,-28,0,0,0,0,0,0,0],[-2,-4,-3,-2,0,0,0,0,0,-22,-28,53,-28,-3,-3,6,0,-3,0,-3,-3],[0,0,0,0,0,0,0,0,0,0,0,-28,56,0,0,0,0,0,0,0,0],[-2,-4,-3,-2,0,0,0,0,0,6,-28,-3,0,53,-3,6,0,-3,0,-3,-3],[-2,-4,-3,-2,0,0,0,0,0,-22,0,-3,0,-3,53,6,0,-3,0,-3,-3],[4,8,6,-52,0,0,0,0,0,-12,0,6,0,6,6,44,0,-22,0,6,-22],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,-28,0,-28,0],[-2,-4,-3,26,0,0,0,0,0,6,0,-3,0,-3,-3,-22,-28,53,-28,-3,-3],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-28,56,0,0],[-2,-4,-3,26,0,0,0,0,0,6,0,-3,0,-3,-3,6,-28,-3,0,53,-3],[-2,-4,-3,26,0,0,0,0,0,6,0,-3,0,-3,-3,-22,0,-3,0,-3,53]]
theorem eliminationExact2 : (stepNumer 21 eliminationStage2).all (fun r => r.all (fun x => x % 20 == 0)) = true := by decide
theorem eliminationSuccessor2 : (stepNumer 21 eliminationStage2).map (List.map (fun x => x/20)) = eliminationStage3 := by decide
theorem eliminationStep2 : bareiss 22 20 eliminationStage2 = bareiss 21 28 eliminationStage3 := by
  exact step_transport 20 20 28 _ _ (by decide) (by decide) (by decide) eliminationExact2 eliminationSuccessor2
def eliminationStage4 : List (List Int) := [[36,-6,-60,0,0,0,0,0,12,0,-6,0,-6,-6,12,0,-6,0,-6,-6],[-6,68,-40,0,0,0,0,0,8,0,-4,0,-4,-4,8,0,-4,0,-4,-4],[-60,-40,320,0,36,0,36,36,8,0,-4,0,-4,-4,-64,0,32,0,32,32],[0,0,0,72,-36,0,-36,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,36,-36,72,-36,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-36,72,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,36,-36,0,0,72,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,36,0,0,0,0,72,0,0,0,0,0,0,0,0,0,0,0,0],[12,8,8,0,0,0,0,0,56,0,-28,0,8,-28,-16,0,8,0,8,8],[0,0,0,0,0,0,0,0,0,72,-36,0,-36,0,0,0,0,0,0,0],[-6,-4,-4,0,0,0,0,0,-28,-36,68,-36,-4,-4,8,0,-4,0,-4,-4],[0,0,0,0,0,0,0,0,0,0,-36,72,0,0,0,0,0,0,0,0],[-6,-4,-4,0,0,0,0,0,8,-36,-4,0,68,-4,8,0,-4,0,-4,-4],[-6,-4,-4,0,0,0,0,0,-28,0,-4,0,-4,68,8,0,-4,0,-4,-4],[12,8,-64,0,0,0,0,0,-16,0,8,0,8,8,56,0,-28,0,8,-28],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,-36,0,-36,0],[-6,-4,32,0,0,0,0,0,8,0,-4,0,-4,-4,-28,-36,68,-36,-4,-4],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-36,72,0,0],[-6,-4,32,0,0,0,0,0,8,0,-4,0,-4,-4,8,-36,-4,0,68,-4],[-6,-4,32,0,0,0,0,0,8,0,-4,0,-4,-4,-28,0,-4,0,-4,68]]
theorem eliminationExact3 : (stepNumer 20 eliminationStage3).all (fun r => r.all (fun x => x % 28 == 0)) = true := by decide
theorem eliminationSuccessor3 : (stepNumer 20 eliminationStage3).map (List.map (fun x => x/28)) = eliminationStage4 := by decide
theorem eliminationStep3 : bareiss 21 28 eliminationStage3 = bareiss 20 36 eliminationStage4 := by
  exact step_transport 19 28 36 _ _ (by decide) (by decide) (by decide) eliminationExact3 eliminationSuccessor3
def eliminationStage5 : List (List Int) := [[67,-50,0,0,0,0,0,10,0,-5,0,-5,-5,10,0,-5,0,-5,-5],[-50,220,0,36,0,36,36,28,0,-14,0,-14,-14,-44,0,22,0,22,22],[0,0,72,-36,0,-36,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,36,-36,72,-36,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-36,72,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,36,-36,0,0,72,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,36,0,0,0,0,72,0,0,0,0,0,0,0,0,0,0,0,0],[10,28,0,0,0,0,0,52,0,-26,0,10,-26,-20,0,10,0,10,10],[0,0,0,0,0,0,0,0,72,-36,0,-36,0,0,0,0,0,0,0],[-5,-14,0,0,0,0,0,-26,-36,67,-36,-5,-5,10,0,-5,0,-5,-5],[0,0,0,0,0,0,0,0,0,-36,72,0,0,0,0,0,0,0,0],[-5,-14,0,0,0,0,0,10,-36,-5,0,67,-5,10,0,-5,0,-5,-5],[-5,-14,0,0,0,0,0,-26,0,-5,0,-5,67,10,0,-5,0,-5,-5],[10,-44,0,0,0,0,0,-20,0,10,0,10,10,52,0,-26,0,10,-26],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,-36,0,-36,0],[-5,22,0,0,0,0,0,10,0,-5,0,-5,-5,-26,-36,67,-36,-5,-5],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-36,72,0,0],[-5,22,0,0,0,0,0,10,0,-5,0,-5,-5,10,-36,-5,0,67,-5],[-5,22,0,0,0,0,0,10,0,-5,0,-5,-5,-26,0,-5,0,-5,67]]
theorem eliminationExact4 : (stepNumer 19 eliminationStage4).all (fun r => r.all (fun x => x % 36 == 0)) = true := by decide
theorem eliminationSuccessor4 : (stepNumer 19 eliminationStage4).map (List.map (fun x => x/36)) = eliminationStage5 := by decide
theorem eliminationStep4 : bareiss 20 36 eliminationStage4 = bareiss 19 36 eliminationStage5 := by
  exact step_transport 18 36 36 _ _ (by decide) (by decide) (by decide) eliminationExact4 eliminationSuccessor4
def eliminationStage6 : List (List Int) := [[340,0,67,0,67,67,66,0,-33,0,-33,-33,-68,0,34,0,34,34],[0,134,-67,0,-67,0,0,0,0,0,0,0,0,0,0,0,0,0],[67,-67,134,-67,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-67,134,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[67,-67,0,0,134,0,0,0,0,0,0,0,0,0,0,0,0,0],[67,0,0,0,0,134,0,0,0,0,0,0,0,0,0,0,0,0],[66,0,0,0,0,0,94,0,-47,0,20,-47,-40,0,20,0,20,20],[0,0,0,0,0,0,0,134,-67,0,-67,0,0,0,0,0,0,0],[-33,0,0,0,0,0,-47,-67,124,-67,-10,-10,20,0,-10,0,-10,-10],[0,0,0,0,0,0,0,0,-67,134,0,0,0,0,0,0,0,0],[-33,0,0,0,0,0,20,-67,-10,0,124,-10,20,0,-10,0,-10,-10],[-33,0,0,0,0,0,-47,0,-10,0,-10,124,20,0,-10,0,-10,-10],[-68,0,0,0,0,0,-40,0,20,0,20,20,94,0,-47,0,20,-47],[0,0,0,0,0,0,0,0,0,0,0,0,0,134,-67,0,-67,0],[34,0,0,0,0,0,20,0,-10,0,-10,-10,-47,-67,124,-67,-10,-10],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-67,134,0,0],[34,0,0,0,0,0,20,0,-10,0,-10,-10,20,-67,-10,0,124,-10],[34,0,0,0,0,0,20,0,-10,0,-10,-10,-47,0,-10,0,-10,124]]
theorem eliminationExact5 : (stepNumer 18 eliminationStage5).all (fun r => r.all (fun x => x % 36 == 0)) = true := by decide
theorem eliminationSuccessor5 : (stepNumer 18 eliminationStage5).map (List.map (fun x => x/36)) = eliminationStage6 := by decide
theorem eliminationStep5 : bareiss 19 36 eliminationStage5 = bareiss 18 67 eliminationStage6 := by
  exact step_transport 17 36 67 _ _ (by decide) (by decide) (by decide) eliminationExact5 eliminationSuccessor5
def eliminationStage7 : List (List Int) := [[680,-340,0,-340,0,0,0,0,0,0,0,0,0,0,0,0,0],[-340,613,-340,-67,-67,-66,0,33,0,33,33,68,0,-34,0,-34,-34],[0,-340,680,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-340,-67,0,613,-67,-66,0,33,0,33,33,68,0,-34,0,-34,-34],[0,-67,0,-67,613,-66,0,33,0,33,33,68,0,-34,0,-34,-34],[0,-66,0,-66,-66,412,0,-206,0,134,-206,-136,0,68,0,68,68],[0,0,0,0,0,0,680,-340,0,-340,0,0,0,0,0,0,0],[0,33,0,33,33,-206,-340,613,-340,-67,-67,68,0,-34,0,-34,-34],[0,0,0,0,0,0,0,-340,680,0,0,0,0,0,0,0,0],[0,33,0,33,33,134,-340,-67,0,613,-67,68,0,-34,0,-34,-34],[0,33,0,33,33,-206,0,-67,0,-67,613,68,0,-34,0,-34,-34],[0,68,0,68,68,-136,0,68,0,68,68,408,0,-204,0,136,-204],[0,0,0,0,0,0,0,0,0,0,0,0,680,-340,0,-340,0],[0,-34,0,-34,-34,68,0,-34,0,-34,-34,-204,-340,612,-340,-68,-68],[0,0,0,0,0,0,0,0,0,0,0,0,0,-340,680,0,0],[0,-34,0,-34,-34,68,0,-34,0,-34,-34,136,-340,-68,0,612,-68],[0,-34,0,-34,-34,68,0,-34,0,-34,-34,-204,0,-68,0,-68,612]]
theorem eliminationExact6 : (stepNumer 17 eliminationStage6).all (fun r => r.all (fun x => x % 67 == 0)) = true := by decide
theorem eliminationSuccessor6 : (stepNumer 17 eliminationStage6).map (List.map (fun x => x/67)) = eliminationStage7 := by decide
theorem eliminationStep6 : bareiss 18 67 eliminationStage6 = bareiss 17 340 eliminationStage7 := by
  exact step_transport 16 67 340 _ _ (by decide) (by decide) (by decide) eliminationExact6 eliminationSuccessor6
def eliminationStage8 : List (List Int) := [[886,-680,-474,-134,-132,0,66,0,66,66,136,0,-68,0,-68,-68],[-680,1360,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-474,0,886,-134,-132,0,66,0,66,66,136,0,-68,0,-68,-68],[-134,0,-134,1226,-132,0,66,0,66,66,136,0,-68,0,-68,-68],[-132,0,-132,-132,824,0,-412,0,268,-412,-272,0,136,0,136,136],[0,0,0,0,0,1360,-680,0,-680,0,0,0,0,0,0,0],[66,0,66,66,-412,-680,1226,-680,-134,-134,136,0,-68,0,-68,-68],[0,0,0,0,0,0,-680,1360,0,0,0,0,0,0,0,0],[66,0,66,66,268,-680,-134,0,1226,-134,136,0,-68,0,-68,-68],[66,0,66,66,-412,0,-134,0,-134,1226,136,0,-68,0,-68,-68],[136,0,136,136,-272,0,136,0,136,136,816,0,-408,0,272,-408],[0,0,0,0,0,0,0,0,0,0,0,1360,-680,0,-680,0],[-68,0,-68,-68,136,0,-68,0,-68,-68,-408,-680,1224,-680,-136,-136],[0,0,0,0,0,0,0,0,0,0,0,0,-680,1360,0,0],[-68,0,-68,-68,136,0,-68,0,-68,-68,272,-680,-136,0,1224,-136],[-68,0,-68,-68,136,0,-68,0,-68,-68,-408,0,-136,0,-136,1224]]
theorem eliminationExact7 : (stepNumer 16 eliminationStage7).all (fun r => r.all (fun x => x % 340 == 0)) = true := by decide
theorem eliminationSuccessor7 : (stepNumer 16 eliminationStage7).map (List.map (fun x => x/340)) = eliminationStage8 := by decide
theorem eliminationStep7 : bareiss 17 340 eliminationStage7 = bareiss 16 680 eliminationStage8 := by
  exact step_transport 15 340 680 _ _ (by decide) (by decide) (by decide) eliminationExact7 eliminationSuccessor7
def eliminationStage9 : List (List Int) := [[1092,-474,-134,-132,0,66,0,66,66,136,0,-68,0,-68,-68],[-474,824,-268,-264,0,132,0,132,132,272,0,-136,0,-136,-136],[-134,-268,1571,-198,0,99,0,99,99,204,0,-102,0,-102,-102],[-132,-264,-198,1048,0,-524,0,362,-524,-328,0,164,0,164,164],[0,0,0,0,1772,-886,0,-886,0,0,0,0,0,0,0],[66,132,99,-524,-886,1591,-886,-181,-181,164,0,-82,0,-82,-82],[0,0,0,0,0,-886,1772,0,0,0,0,0,0,0,0],[66,132,99,362,-886,-181,0,1591,-181,164,0,-82,0,-82,-82],[66,132,99,-524,0,-181,0,-181,1591,164,0,-82,0,-82,-82],[136,272,204,-328,0,164,0,164,164,1036,0,-518,0,368,-518],[0,0,0,0,0,0,0,0,0,0,1772,-886,0,-886,0],[-68,-136,-102,164,0,-82,0,-82,-82,-518,-886,1588,-886,-184,-184],[0,0,0,0,0,0,0,0,0,0,0,-886,1772,0,0],[-68,-136,-102,164,0,-82,0,-82,-82,368,-886,-184,0,1588,-184],[-68,-136,-102,164,0,-82,0,-82,-82,-518,0,-184,0,-184,1588]]
theorem eliminationExact8 : (stepNumer 15 eliminationStage8).all (fun r => r.all (fun x => x % 680 == 0)) = true := by decide
theorem eliminationSuccessor8 : (stepNumer 15 eliminationStage8).map (List.map (fun x => x/680)) = eliminationStage9 := by decide
theorem eliminationStep8 : bareiss 16 680 eliminationStage8 = bareiss 15 886 eliminationStage9 := by
  exact step_transport 14 680 886 _ _ (by decide) (by decide) (by decide) eliminationExact8 eliminationSuccessor8
def eliminationStage10 : List (List Int) := [[762,-402,-396,0,198,0,198,198,408,0,-204,0,-204,-204],[-402,1916,-264,0,132,0,132,132,272,0,-136,0,-136,-136],[-396,-264,1272,0,-636,0,456,-636,-384,0,192,0,192,192],[0,0,0,2184,-1092,0,-1092,0,0,0,0,0,0,0],[198,132,-636,-1092,1956,-1092,-228,-228,192,0,-96,0,-96,-96],[0,0,0,0,-1092,2184,0,0,0,0,0,0,0,0],[198,132,456,-1092,-228,0,1956,-228,192,0,-96,0,-96,-96],[198,132,-636,0,-228,0,-228,1956,192,0,-96,0,-96,-96],[408,272,-384,0,192,0,192,192,1256,0,-628,0,464,-628],[0,0,0,0,0,0,0,0,0,2184,-1092,0,-1092,0],[-204,-136,192,0,-96,0,-96,-96,-628,-1092,1952,-1092,-232,-232],[0,0,0,0,0,0,0,0,0,0,-1092,2184,0,0],[-204,-136,192,0,-96,0,-96,-96,464,-1092,-232,0,1952,-232],[-204,-136,192,0,-96,0,-96,-96,-628,0,-232,0,-232,1952]]
theorem eliminationExact9 : (stepNumer 14 eliminationStage9).all (fun r => r.all (fun x => x % 886 == 0)) = true := by decide
theorem eliminationSuccessor9 : (stepNumer 14 eliminationStage9).map (List.map (fun x => x/886)) = eliminationStage10 := by decide
theorem eliminationStep9 : bareiss 15 886 eliminationStage9 = bareiss 14 1092 eliminationStage10 := by
  exact step_transport 13 886 1092 _ _ (by decide) (by decide) (by decide) eliminationExact9 eliminationSuccessor9
def eliminationStage11 : List (List Int) := [[1189,-330,0,165,0,165,165,340,0,-170,0,-170,-170],[-330,744,0,-372,0,390,-372,-120,0,60,0,60,60],[0,0,1524,-762,0,-762,0,0,0,0,0,0,0],[165,-372,-762,1329,-762,-195,-195,60,0,-30,0,-30,-30],[0,0,0,-762,1524,0,0,0,0,0,0,0,0],[165,390,-762,-195,0,1329,-195,60,0,-30,0,-30,-30],[165,-372,0,-195,0,-195,1329,60,0,-30,0,-30,-30],[340,-120,0,60,0,60,60,724,0,-362,0,400,-362],[0,0,0,0,0,0,0,0,1524,-762,0,-762,0],[-170,60,0,-30,0,-30,-30,-362,-762,1324,-762,-200,-200],[0,0,0,0,0,0,0,0,0,-762,1524,0,0],[-170,60,0,-30,0,-30,-30,400,-762,-200,0,1324,-200],[-170,60,0,-30,0,-30,-30,-362,0,-200,0,-200,1324]]
theorem eliminationExact10 : (stepNumer 13 eliminationStage10).all (fun r => r.all (fun x => x % 1092 == 0)) = true := by decide
theorem eliminationSuccessor10 : (stepNumer 13 eliminationStage10).map (List.map (fun x => x/1092)) = eliminationStage11 := by decide
theorem eliminationStep10 : bareiss 14 1092 eliminationStage10 = bareiss 13 762 eliminationStage11 := by
  exact step_transport 12 1092 762 _ _ (by decide) (by decide) (by decide) eliminationExact10 eliminationSuccessor10
def eliminationStage12 : List (List Int) := [[1018,0,-509,0,680,-509,-40,0,20,0,20,20],[0,2378,-1189,0,-1189,0,0,0,0,0,0,0],[-509,-1189,2038,-1189,-340,-340,20,0,-10,0,-10,-10],[0,0,-1189,2378,0,0,0,0,0,0,0,0],[680,-1189,-340,0,2038,-340,20,0,-10,0,-10,-10],[-509,0,-340,0,-340,2038,20,0,-10,0,-10,-10],[-40,0,20,0,20,20,978,0,-489,0,700,-489],[0,0,0,0,0,0,0,2378,-1189,0,-1189,0],[20,0,-10,0,-10,-10,-489,-1189,2028,-1189,-350,-350],[0,0,0,0,0,0,0,0,-1189,2378,0,0],[20,0,-10,0,-10,-10,700,-1189,-350,0,2028,-350],[20,0,-10,0,-10,-10,-489,0,-350,0,-350,2028]]
theorem eliminationExact11 : (stepNumer 12 eliminationStage11).all (fun r => r.all (fun x => x % 762 == 0)) = true := by decide
theorem eliminationSuccessor11 : (stepNumer 12 eliminationStage11).map (List.map (fun x => x/762)) = eliminationStage12 := by decide
theorem eliminationStep11 : bareiss 13 762 eliminationStage11 = bareiss 12 1189 eliminationStage12 := by
  exact step_transport 11 762 1189 _ _ (by decide) (by decide) (by decide) eliminationExact11 eliminationSuccessor11
def eliminationStage13 : List (List Int) := [[2036,-1018,0,-1018,0,0,0,0,0,0,0],[-1018,1527,-1018,0,-509,0,0,0,0,0,0],[0,-1018,2036,0,0,0,0,0,0,0,0],[-1018,0,0,1356,0,40,0,-20,0,-20,-20],[0,-509,0,0,1527,0,0,0,0,0,0],[0,0,0,40,0,836,0,-418,0,600,-418],[0,0,0,0,0,0,2036,-1018,0,-1018,0],[0,0,0,-20,0,-418,-1018,1736,-1018,-300,-300],[0,0,0,0,0,0,0,-1018,2036,0,0],[0,0,0,-20,0,600,-1018,-300,0,1736,-300],[0,0,0,-20,0,-418,0,-300,0,-300,1736]]
theorem eliminationExact12 : (stepNumer 11 eliminationStage12).all (fun r => r.all (fun x => x % 1189 == 0)) = true := by decide
theorem eliminationSuccessor12 : (stepNumer 11 eliminationStage12).map (List.map (fun x => x/1189)) = eliminationStage13 := by decide
theorem eliminationStep12 : bareiss 12 1189 eliminationStage12 = bareiss 11 1018 eliminationStage13 := by
  exact step_transport 10 1189 1018 _ _ (by decide) (by decide) (by decide) eliminationExact12 eliminationSuccessor12
def eliminationStage14 : List (List Int) := [[2036,-2036,-1018,-1018,0,0,0,0,0,0],[-2036,4072,0,0,0,0,0,0,0,0],[-1018,0,1694,0,80,0,-40,0,-40,-40],[-1018,0,0,3054,0,0,0,0,0,0],[0,0,80,0,1672,0,-836,0,1200,-836],[0,0,0,0,0,4072,-2036,0,-2036,0],[0,0,-40,0,-836,-2036,3472,-2036,-600,-600],[0,0,0,0,0,0,-2036,4072,0,0],[0,0,-40,0,1200,-2036,-600,0,3472,-600],[0,0,-40,0,-836,0,-600,0,-600,3472]]
theorem eliminationExact13 : (stepNumer 10 eliminationStage13).all (fun r => r.all (fun x => x % 1018 == 0)) = true := by decide
theorem eliminationSuccessor13 : (stepNumer 10 eliminationStage13).map (List.map (fun x => x/1018)) = eliminationStage14 := by decide
theorem eliminationStep13 : bareiss 11 1018 eliminationStage13 = bareiss 10 2036 eliminationStage14 := by
  exact step_transport 9 1018 2036 _ _ (by decide) (by decide) (by decide) eliminationExact13 eliminationSuccessor13
def eliminationStage15 : List (List Int) := [[2036,-1018,-1018,0,0,0,0,0,0],[-1018,1185,-509,80,0,-40,0,-40,-40],[-1018,-509,2545,0,0,0,0,0,0],[0,80,0,1672,0,-836,0,1200,-836],[0,0,0,0,4072,-2036,0,-2036,0],[0,-40,0,-836,-2036,3472,-2036,-600,-600],[0,0,0,0,0,-2036,4072,0,0],[0,-40,0,1200,-2036,-600,0,3472,-600],[0,-40,0,-836,0,-600,0,-600,3472]]
theorem eliminationExact14 : (stepNumer 9 eliminationStage14).all (fun r => r.all (fun x => x % 2036 == 0)) = true := by decide
theorem eliminationSuccessor14 : (stepNumer 9 eliminationStage14).map (List.map (fun x => x/2036)) = eliminationStage15 := by decide
theorem eliminationStep14 : bareiss 10 2036 eliminationStage14 = bareiss 9 2036 eliminationStage15 := by
  exact step_transport 8 2036 2036 _ _ (by decide) (by decide) (by decide) eliminationExact14 eliminationSuccessor14
def eliminationStage16 : List (List Int) := [[676,-1018,80,0,-40,0,-40,-40],[-1018,2036,0,0,0,0,0,0],[80,0,1672,0,-836,0,1200,-836],[0,0,0,4072,-2036,0,-2036,0],[-40,0,-836,-2036,3472,-2036,-600,-600],[0,0,0,0,-2036,4072,0,0],[-40,0,1200,-2036,-600,0,3472,-600],[-40,0,-836,0,-600,0,-600,3472]]
theorem eliminationExact15 : (stepNumer 8 eliminationStage15).all (fun r => r.all (fun x => x % 2036 == 0)) = true := by decide
theorem eliminationSuccessor15 : (stepNumer 8 eliminationStage15).map (List.map (fun x => x/2036)) = eliminationStage16 := by decide
theorem eliminationStep15 : bareiss 9 2036 eliminationStage15 = bareiss 8 2036 eliminationStage16 := by
  exact step_transport 7 2036 2036 _ _ (by decide) (by decide) (by decide) eliminationExact15 eliminationSuccessor15
def eliminationStage17 : List (List Int) := [[167,40,0,-20,0,-20,-20],[40,552,0,-276,0,400,-276],[0,0,1352,-676,0,-676,0],[-20,-276,-676,1152,-676,-200,-200],[0,0,0,-676,1352,0,0],[-20,400,-676,-200,0,1152,-200],[-20,-276,0,-200,0,-200,1152]]
theorem eliminationExact16 : (stepNumer 7 eliminationStage16).all (fun r => r.all (fun x => x % 2036 == 0)) = true := by decide
theorem eliminationSuccessor16 : (stepNumer 7 eliminationStage16).map (List.map (fun x => x/2036)) = eliminationStage17 := by decide
theorem eliminationStep16 : bareiss 8 2036 eliminationStage16 = bareiss 7 676 eliminationStage17 := by
  exact step_transport 6 2036 676 _ _ (by decide) (by decide) (by decide) eliminationExact16 eliminationSuccessor16
def eliminationStage18 : List (List Int) := [[134,0,-67,0,100,-67],[0,334,-167,0,-167,0],[-67,-167,284,-167,-50,-50],[0,0,-167,334,0,0],[100,-167,-50,0,284,-50],[-67,0,-50,0,-50,284]]
theorem eliminationExact17 : (stepNumer 6 eliminationStage17).all (fun r => r.all (fun x => x % 676 == 0)) = true := by decide
theorem eliminationSuccessor17 : (stepNumer 6 eliminationStage17).map (List.map (fun x => x/676)) = eliminationStage18 := by decide
theorem eliminationStep17 : bareiss 7 676 eliminationStage17 = bareiss 6 167 eliminationStage18 := by
  exact step_transport 5 676 167 _ _ (by decide) (by decide) (by decide) eliminationExact17 eliminationSuccessor17
def eliminationStage19 : List (List Int) := [[268,-134,0,-134,0],[-134,201,-134,0,-67],[0,-134,268,0,0],[-134,0,0,168,0],[0,-67,0,0,201]]
theorem eliminationExact18 : (stepNumer 5 eliminationStage18).all (fun r => r.all (fun x => x % 167 == 0)) = true := by decide
theorem eliminationSuccessor18 : (stepNumer 5 eliminationStage18).map (List.map (fun x => x/167)) = eliminationStage19 := by decide
theorem eliminationStep18 : bareiss 6 167 eliminationStage18 = bareiss 5 134 eliminationStage19 := by
  exact step_transport 4 167 134 _ _ (by decide) (by decide) (by decide) eliminationExact18 eliminationSuccessor18
def eliminationStage20 : List (List Int) := [[268,-268,-134,-134],[-268,536,0,0],[-134,0,202,0],[-134,0,0,402]]
theorem eliminationExact19 : (stepNumer 4 eliminationStage19).all (fun r => r.all (fun x => x % 134 == 0)) = true := by decide
theorem eliminationSuccessor19 : (stepNumer 4 eliminationStage19).map (List.map (fun x => x/134)) = eliminationStage20 := by decide
theorem eliminationStep19 : bareiss 5 134 eliminationStage19 = bareiss 4 268 eliminationStage20 := by
  exact step_transport 3 134 268 _ _ (by decide) (by decide) (by decide) eliminationExact19 eliminationSuccessor19
def eliminationStage21 : List (List Int) := [[268,-134,-134],[-134,135,-67],[-134,-67,335]]
theorem eliminationExact20 : (stepNumer 3 eliminationStage20).all (fun r => r.all (fun x => x % 268 == 0)) = true := by decide
theorem eliminationSuccessor20 : (stepNumer 3 eliminationStage20).map (List.map (fun x => x/268)) = eliminationStage21 := by decide
theorem eliminationStep20 : bareiss 4 268 eliminationStage20 = bareiss 3 268 eliminationStage21 := by
  exact step_transport 2 268 268 _ _ (by decide) (by decide) (by decide) eliminationExact20 eliminationSuccessor20
def eliminationStage22 : List (List Int) := [[68,-134],[-134,268]]
theorem eliminationExact21 : (stepNumer 2 eliminationStage21).all (fun r => r.all (fun x => x % 268 == 0)) = true := by decide
theorem eliminationSuccessor21 : (stepNumer 2 eliminationStage21).map (List.map (fun x => x/268)) = eliminationStage22 := by decide
theorem eliminationStep21 : bareiss 3 268 eliminationStage21 = bareiss 2 268 eliminationStage22 := by
  exact step_transport 1 268 268 _ _ (by decide) (by decide) (by decide) eliminationExact21 eliminationSuccessor21
def eliminationStage23 : List (List Int) := [[1]]
theorem eliminationExact22 : (stepNumer 1 eliminationStage22).all (fun r => r.all (fun x => x % 268 == 0)) = true := by decide
theorem eliminationSuccessor22 : (stepNumer 1 eliminationStage22).map (List.map (fun x => x/268)) = eliminationStage23 := by decide
theorem eliminationStep22 : bareiss 2 268 eliminationStage22 = bareiss 1 68 eliminationStage23 := by
  exact step_transport 0 268 68 _ _ (by decide) (by decide) (by decide) eliminationExact22 eliminationSuccessor22
theorem gram24_elimination_kernel : bareiss 24 1 gram24 = some 1 := by
  rw [all_gram_rows]
  change bareiss 24 1 eliminationStage0 = some 1
  rw [eliminationStep0, eliminationStep1, eliminationStep2, eliminationStep3, eliminationStep4, eliminationStep5, eliminationStep6, eliminationStep7, eliminationStep8, eliminationStep9, eliminationStep10, eliminationStep11, eliminationStep12, eliminationStep13, eliminationStep14, eliminationStep15, eliminationStep16, eliminationStep17, eliminationStep18, eliminationStep19, eliminationStep20, eliminationStep21, eliminationStep22]
  rfl
#print axioms gram24_elimination_kernel
end SignalY.NiemeierGlue
