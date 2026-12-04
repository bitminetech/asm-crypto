import Reference.X25519

namespace Crypto.X25519

open Crypto.X25519.Add (modulus)

inductive Slot
  | u | x2 | z2 | x3 | z3 | a | aa | b | bb | e | c | d | da | cb | temp
  deriving DecidableEq

def Slot.offset : Slot → Nat
  | .u => 32 | .x2 => 64 | .z2 => 96 | .x3 => 128 | .z3 => 160
  | .a => 192 | .aa => 224 | .b => 256 | .bb => 288 | .e => 320 | .c => 352
  | .d => 384 | .da => 416 | .cb => 448 | .temp => 480

inductive Work
  | add (dest left right : Slot)
  | sub (dest left right : Slot)
  | mul (dest left right : Slot)
  | scale (dest input : Slot)

def WordImage := Slot → Nat

def WordImage.store (memory : WordImage) (dest : Slot) (value : Nat) : WordImage :=
  fun read => if read = dest then value else memory read

def Work.runWith (sub : Nat → Nat → Nat) (memory : WordImage) : Work → WordImage
  | .add dest left right => memory.store dest (addMod (memory left) (memory right))
  | .sub dest left right =>
      memory.store dest (sub (memory left) (memory right))
  | .mul dest left right => memory.store dest (mulMod (memory left) (memory right))
  | .scale dest input => memory.store dest (mulMod 121665 (memory input))

def Work.run : WordImage → Work → WordImage := Work.runWith subMod

private def opening : List Work :=
  [.add .a .x2 .z2, .mul .aa .a .a, .sub .b .x2 .z2, .mul .bb .b .b,
   .sub .e .aa .bb, .add .c .x3 .z3, .sub .d .x3 .z3]

private def differential : List Work :=
  [.mul .da .d .a, .mul .cb .c .b, .add .temp .da .cb, .mul .x3 .temp .temp,
   .sub .temp .da .cb, .mul .temp .temp .temp, .mul .z3 .u .temp]

private def doubling : List Work :=
  [.mul .x2 .aa .bb, .scale .temp .e, .add .temp .aa .temp, .mul .z2 .e .temp]

/-- The 18 field operations between the two swaps and the public loop latch. -/
def workSchedule : List Work := opening ++ differential ++ doubling

private def preparation (sub : Nat → Nat → Nat) (memory : WordImage) : WordImage :=
  opening.foldl (Work.runWith sub) memory

private def combine (sub : Nat → Nat → Nat) (memory : WordImage) : WordImage :=
  differential.foldl (Work.runWith sub) memory

private def complete (sub : Nat → Nat → Nat) (memory : WordImage) : WordImage :=
  doubling.foldl (Work.runWith sub) memory

private def executeWith (sub : Nat → Nat → Nat) (memory : WordImage) : WordImage := workSchedule.foldl (Work.runWith sub) memory

def project (memory : WordImage) (previous : Bool) : LadderState :=
  ⟨memory .x2, memory .z2, memory .x3, memory .z3, previous⟩

private theorem segments (sub : Nat → Nat → Nat) (memory : WordImage) :
    executeWith sub memory = complete sub (combine sub (preparation sub memory)) := by
  simp only [executeWith, workSchedule, List.foldl_append, preparation, combine, complete]

private theorem preparation_u (sub : Nat → Nat → Nat) (memory : WordImage) :
    preparation sub memory .u = memory .u := by
  rfl

private theorem preparation_a (sub : Nat → Nat → Nat) (memory : WordImage) :
    preparation sub memory .a = addMod (memory .x2) (memory .z2) := by
  rfl

private theorem preparation_b (sub : Nat → Nat → Nat) (memory : WordImage) :
    preparation sub memory .b = sub (memory .x2) (memory .z2) := by
  rfl

private theorem preparation_c (sub : Nat → Nat → Nat) (memory : WordImage) :
    preparation sub memory .c = addMod (memory .x3) (memory .z3) := by
  rfl

private theorem preparation_d (sub : Nat → Nat → Nat) (memory : WordImage) :
    preparation sub memory .d = sub (memory .x3) (memory .z3) := by
  rfl

private theorem preparation_aa (sub : Nat → Nat → Nat) (memory : WordImage) :
    preparation sub memory .aa = squareMod (addMod (memory .x2) (memory .z2)) := by
  rfl

private theorem preparation_bb (sub : Nat → Nat → Nat) (memory : WordImage) :
    preparation sub memory .bb = squareMod (sub (memory .x2) (memory .z2)) := by
  rfl

private theorem preparation_e (sub : Nat → Nat → Nat) (memory : WordImage) :
    preparation sub memory .e = sub (squareMod (addMod (memory .x2) (memory .z2))) (squareMod (sub (memory .x2) (memory .z2))) := by
  rfl

private theorem combine_u (sub : Nat → Nat → Nat) (memory : WordImage) :
    combine sub memory .u = memory .u := by
  rfl

private theorem combine_aa (sub : Nat → Nat → Nat) (memory : WordImage) :
    combine sub memory .aa = memory .aa := by
  rfl

private theorem combine_bb (sub : Nat → Nat → Nat) (memory : WordImage) :
    combine sub memory .bb = memory .bb := by
  rfl

private theorem combine_e (sub : Nat → Nat → Nat) (memory : WordImage) :
    combine sub memory .e = memory .e := by
  rfl

private theorem combine_x3 (sub : Nat → Nat → Nat) (memory : WordImage) :
    combine sub memory .x3 = squareMod (addMod (mulMod (memory .d) (memory .a)) (mulMod (memory .c) (memory .b))) := by
  rfl

private theorem combine_z3 (sub : Nat → Nat → Nat) (memory : WordImage) :
    combine sub memory .z3 = mulMod (memory .u) (squareMod (sub (mulMod (memory .d) (memory .a)) (mulMod (memory .c) (memory .b)))) := by
  rfl

private theorem complete_u (sub : Nat → Nat → Nat) (memory : WordImage) :
    complete sub memory .u = memory .u := by
  rfl

private theorem complete_x3 (sub : Nat → Nat → Nat) (memory : WordImage) :
    complete sub memory .x3 = memory .x3 := by
  rfl

private theorem complete_z3 (sub : Nat → Nat → Nat) (memory : WordImage) :
    complete sub memory .z3 = memory .z3 := by
  rfl

private theorem complete_x2 (sub : Nat → Nat → Nat) (memory : WordImage) :
    complete sub memory .x2 = mulMod (memory .aa) (memory .bb) := by
  rfl

private theorem complete_z2 (sub : Nat → Nat → Nat) (memory : WordImage) :
    complete sub memory .z2 = mulMod (memory .e) (addMod (memory .aa) (mulMod 121665 (memory .e))) := by
  rfl

private theorem execute_preserves_u (sub : Nat → Nat → Nat) (memory : WordImage) : executeWith sub memory .u = memory .u := by
  rw [segments, complete_u, combine_u, preparation_u]

def executeWork (memory : WordImage) : WordImage := workSchedule.foldl Work.run memory

theorem work_preserves_u (memory : WordImage) : executeWork memory .u = memory .u :=
  execute_preserves_u subMod memory

private def finish (u : Nat) (current : LadderState) (bit : Bool) : LadderState :=
  ladderStep u bit { current with previousBit := bit }

private theorem finish_after_swap (u : Nat) (before : LadderState) (bit : Bool) :
    finish u (before.swap (before.previousBit != bit)) bit = ladderStep u bit before := by
  simp [finish, ladderStep, LadderState.swap]

private def finishWith (sub : Nat → Nat → Nat) (u : Nat) (current : LadderState)
    (bit : Bool) : LadderState :=
  let a := addMod current.x2 current.z2
  let aa := squareMod a
  let b := sub current.x2 current.z2
  let bb := squareMod b
  let e := sub aa bb
  let da := mulMod (sub current.x3 current.z3) a
  let cb := mulMod (addMod current.x3 current.z3) b
  ⟨mulMod aa bb, mulMod e (addMod aa (mulMod 121665 e)),
    squareMod (addMod da cb), mulMod u (squareMod (sub da cb)), bit⟩

private theorem execute_results (sub : Nat → Nat → Nat) (memory : WordImage) (bit : Bool) :
    project (executeWith sub memory) bit = finishWith sub (memory .u) (project memory bit) bit := by
  rw [segments]
  simp only [project, finishWith, complete_x2, complete_z2, complete_x3, complete_z3,
    combine_aa, combine_bb, combine_e, combine_x3, combine_z3,
    preparation_aa, preparation_bb, preparation_e, preparation_a, preparation_b,
    preparation_c, preparation_d, preparation_u]

private theorem finish_specialization (memory : WordImage) (bit : Bool) :
    finishWith subMod (memory .u) (project memory bit) bit =
      finish (memory .u) (project memory bit) bit := by
  simp [finishWith, finish, project, ladderStep, LadderState.swap]

/-- The machine work schedule is equivalent to a ladder step once the two swaps
have selected the input projective points. -/
theorem work_matches_step (memory : WordImage) (previous bit : Bool) (before : LadderState)
    (selected : project memory previous = (before.swap (before.previousBit != bit))) :
    project (executeWork memory) bit = ladderStep (memory .u) bit before := by
  have step : project (executeWork memory) bit = finish (memory .u) (project memory bit) bit :=
    (execute_results subMod memory bit).trans (finish_specialization memory bit)
  have h : project memory bit = { project memory previous with previousBit := bit } := rfl
  rw [step, h, selected]
  exact finish_after_swap (memory .u) before bit

end Crypto.X25519
