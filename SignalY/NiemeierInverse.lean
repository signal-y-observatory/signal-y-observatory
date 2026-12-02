import SignalY.NiemeierGlue
namespace SignalY.NiemeierGlue
def explicitGram : List (List Int) := [[10,0,1,0,1,1,10,0,0,0,0,0,-2,0,1,0,1,1,-2,0,1,0,1,1],[0,2,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,-1,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,-1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[10,0,0,0,0,0,20,0,1,0,1,1,-2,0,1,0,1,1,-4,0,2,0,2,2],[0,0,0,0,0,0,0,2,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,-1,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,-1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0],[-2,0,0,0,0,0,-2,0,0,0,0,0,2,0,-1,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,-1,0,-1,0,0,0,0,0,0,0],[1,0,0,0,0,0,1,0,0,0,0,0,-1,-1,2,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,2,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,1,0,0,0,0,0,0,-1,0,0,2,0,0,0,0,0,0,0],[1,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,2,0,0,0,0,0,0],[-2,0,0,0,0,0,-4,0,0,0,0,0,0,0,0,0,0,0,2,0,-1,0,0,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,-1,0,-1,0],[1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,-1,-1,2,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,2,0,0],[1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,2,0],[1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,2]]
def inverseRows : List (List Int) := [[30,-42,-48,-24,-36,-15,0,0,0,0,0,0,-10,-50,-60,-30,-40,-20,-10,-50,-60,-30,-40,-20],[-42,60,68,34,51,21,0,0,0,0,0,0,14,70,84,42,56,28,14,70,84,42,56,28],[-48,68,78,39,58,24,0,0,0,0,0,0,16,80,96,48,64,32,16,80,96,48,64,32],[-24,34,39,20,29,12,0,0,0,0,0,0,8,40,48,24,32,16,8,40,48,24,32,16],[-36,51,58,29,44,18,0,0,0,0,0,0,12,60,72,36,48,24,12,60,72,36,48,24],[-15,21,24,12,18,8,0,0,0,0,0,0,5,25,30,15,20,10,5,25,30,15,20,10],[0,0,0,0,0,0,30,-42,-48,-24,-36,-15,-10,-50,-60,-30,-40,-20,-20,-100,-120,-60,-80,-40],[0,0,0,0,0,0,-42,60,68,34,51,21,14,70,84,42,56,28,28,140,168,84,112,56],[0,0,0,0,0,0,-48,68,78,39,58,24,16,80,96,48,64,32,32,160,192,96,128,64],[0,0,0,0,0,0,-24,34,39,20,29,12,8,40,48,24,32,16,16,80,96,48,64,32],[0,0,0,0,0,0,-36,51,58,29,44,18,12,60,72,36,48,24,24,120,144,72,96,48],[0,0,0,0,0,0,-15,21,24,12,18,8,5,25,30,15,20,10,10,50,60,30,40,20],[-10,14,16,8,12,5,-10,14,16,8,12,5,10,36,44,22,28,15,10,50,60,30,40,20],[-50,70,80,40,60,25,-50,70,80,40,60,25,36,170,204,102,135,68,50,250,300,150,200,100],[-60,84,96,48,72,30,-60,84,96,48,72,30,44,204,246,123,162,82,60,300,360,180,240,120],[-30,42,48,24,36,15,-30,42,48,24,36,15,22,102,123,62,81,41,30,150,180,90,120,60],[-40,56,64,32,48,20,-40,56,64,32,48,20,28,135,162,81,108,54,40,200,240,120,160,80],[-20,28,32,16,24,10,-20,28,32,16,24,10,15,68,82,41,54,28,20,100,120,60,80,40],[-10,14,16,8,12,5,-20,28,32,16,24,10,10,50,60,30,40,20,20,86,104,52,68,35],[-50,70,80,40,60,25,-100,140,160,80,120,50,50,250,300,150,200,100,86,420,504,252,335,168],[-60,84,96,48,72,30,-120,168,192,96,144,60,60,300,360,180,240,120,104,504,606,303,402,202],[-30,42,48,24,36,15,-60,84,96,48,72,30,30,150,180,90,120,60,52,252,303,152,201,101],[-40,56,64,32,48,20,-80,112,128,64,96,40,40,200,240,120,160,80,68,335,402,201,268,134],[-20,28,32,16,24,10,-40,56,64,32,48,20,20,100,120,60,80,40,35,168,202,101,134,68]]
def checkRow (i : Nat) : Bool := (List.range 24).all (fun j => ((List.range 24).foldl (fun s k => s + entry explicitGram i k * entry inverseRows k j) 0) == (if i=j then 1 else 0))
set_option maxRecDepth 4096
set_option maxHeartbeats 0 in
theorem gram_row_0 : gram24[0]? = explicitGram[0]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_0 : checkRow 0 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_1 : gram24[1]? = explicitGram[1]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_1 : checkRow 1 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_2 : gram24[2]? = explicitGram[2]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_2 : checkRow 2 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_3 : gram24[3]? = explicitGram[3]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_3 : checkRow 3 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_4 : gram24[4]? = explicitGram[4]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_4 : checkRow 4 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_5 : gram24[5]? = explicitGram[5]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_5 : checkRow 5 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_6 : gram24[6]? = explicitGram[6]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_6 : checkRow 6 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_7 : gram24[7]? = explicitGram[7]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_7 : checkRow 7 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_8 : gram24[8]? = explicitGram[8]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_8 : checkRow 8 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_9 : gram24[9]? = explicitGram[9]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_9 : checkRow 9 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_10 : gram24[10]? = explicitGram[10]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_10 : checkRow 10 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_11 : gram24[11]? = explicitGram[11]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_11 : checkRow 11 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_12 : gram24[12]? = explicitGram[12]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_12 : checkRow 12 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_13 : gram24[13]? = explicitGram[13]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_13 : checkRow 13 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_14 : gram24[14]? = explicitGram[14]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_14 : checkRow 14 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_15 : gram24[15]? = explicitGram[15]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_15 : checkRow 15 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_16 : gram24[16]? = explicitGram[16]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_16 : checkRow 16 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_17 : gram24[17]? = explicitGram[17]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_17 : checkRow 17 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_18 : gram24[18]? = explicitGram[18]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_18 : checkRow 18 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_19 : gram24[19]? = explicitGram[19]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_19 : checkRow 19 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_20 : gram24[20]? = explicitGram[20]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_20 : checkRow 20 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_21 : gram24[21]? = explicitGram[21]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_21 : checkRow 21 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_22 : gram24[22]? = explicitGram[22]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_22 : checkRow 22 = true := by decide
set_option maxHeartbeats 0 in
theorem gram_row_23 : gram24[23]? = explicitGram[23]? := by decide
set_option maxHeartbeats 0 in
theorem inverse_row_23 : checkRow 23 = true := by decide
end SignalY.NiemeierGlue