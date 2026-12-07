import Proofs.P256PointLoad.X86CopyOne

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.ARM64 (fieldValue)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

theorem compute_coordinates {base : Val} {c : Invocation base} {s : Cpu} {trace}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s)
    (site : s.rip = base + 216#64) (slots : (workAt c.cpu).Holds (byteView s.mem) (parsedSlots c)) :
    ∃ events out, LinkedReplay (family base) c.authority c.cpu events out ∧ Engine c out ∧ out.rip = base + 434#64 ∧
      (workAt c.cpu).Computed (byteView out.mem)
        (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false)
        (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true) := by
  let x := coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false
  let y := coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true
  let r2 := Crypto.P256.ModMul.radix ^ 2 % prime
  let xM := fieldValue .mul prime x r2
  let yM := fieldValue .mul prime y r2
  let xSquared := fieldValue .mul prime xM xM
  let xCubed := fieldValue .mul prime xSquared xM
  let twiceX := fieldValue .add prime xM xM
  let threeX := fieldValue .add prime twiceX xM
  let difference := fieldValue .sub prime xCubed threeX
  obtain ⟨_, _, step0, pc0, engine0, state0⟩ :=
    planned_call history engine slots 0 site (a := x) (b := r2) rfl rfl
  have through0 := history.append step0
  obtain ⟨_, _, step1, pc1, engine1, state1⟩ :=
    planned_call through0 engine0 state0 1 pc0 (a := y) (b := r2) rfl rfl
  have through1 := through0.append step1
  obtain ⟨_, copy, engineZ, pcZ, stateZ⟩ := take_copy through1 engine1 state1 pc1
  have throughZ := through1.append copy
  obtain ⟨_, _, step2, pc2, engine2, state2⟩ :=
    planned_call throughZ engineZ stateZ 2 pcZ (a := xM) (b := xM) rfl rfl
  have through2 := throughZ.append step2
  obtain ⟨_, _, step3, pc3, engine3, state3⟩ :=
    planned_call through2 engine2 state2 3 pc2 (a := xSquared) (b := xM) rfl rfl
  have through3 := through2.append step3
  obtain ⟨_, _, step4, pc4, engine4, state4⟩ :=
    planned_call through3 engine3 state3 4 pc3 (a := xM) (b := xM) rfl rfl
  have through4 := through3.append step4
  obtain ⟨_, _, step5, pc5, engine5, state5⟩ :=
    planned_call through4 engine4 state4 5 pc4 (a := twiceX) (b := xM) rfl rfl
  have through5 := through4.append step5
  obtain ⟨_, _, step6, pc6, engine6, state6⟩ :=
    planned_call through5 engine5 state5 6 pc5 (a := xCubed) (b := threeX) rfl rfl
  have through6 := through5.append step6
  obtain ⟨_, _, step7, pc7, engine7, state7⟩ :=
    planned_call through6 engine6 state6 7 pc6 (a := difference) (b := montgomery coefficient) rfl rfl
  have through7 := through6.append step7
  obtain ⟨_, _, step8, pc8, engine8, state8⟩ :=
    planned_call through7 engine7 state7 8 pc7 (a := yM) (b := yM) rfl rfl
  have through8 := through7.append step8

  have xValue := (state8 .pointX xM rfl).1
  have yValue := (state8 .pointY yM rfl).1
  exact ⟨_, _, through8, engine8, pc8, ⟨xValue.trans (montgomery_encode x), yValue.trans (montgomery_encode y),
    (state8 .pointZ (montgomery 1) rfl).1, (state8 .temporary (squareForCheck y) rfl).1,
    (state8 .localX (rhsForCheck x) rfl).1⟩⟩

end Crypto.P256.PointLoad.X86_64
