import Proofs.BlsFp6AddStandard.X86Code
import Proofs.BlsFp2AddStandard.X86Linked

namespace Crypto.BlsFp6AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFp2AddStandard.X86_64 (enter leave)
open Crypto.P256.ModAdd.X86_64
  (LocalForm Replay checkFragment DataGrants fragment_replay decodeAt loaded fetch_loaded dataAccesses)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)

abbrev ChildImage := Crypto.BlsFp2AddStandard.X86_64.ImageId

inductive ImageId where
  | wrapper
  | child (image : ChildImage)

def childBase (sha : Bool) (base : Val) : Val := base + BitVec.ofInt 64 (childDelta sha)

def ImageId.project : ImageId → ChildImage
  | .wrapper => .wrapper
  | .child part => part

def family (sha : Bool) (base : Val) : Family ImageId :=
  let child := Crypto.BlsFp2AddStandard.X86_64.family sha (childBase sha base)
  {
    bytes := fun image => match image with
      | .wrapper => bytes sha
      | .child part => child.bytes part
    address := fun image => match image with
      | .wrapper => base
      | .child part => child.address part
    decoder := fun image => child.decoder image.project
    form := fun image => child.form image.project
    observes := fun image => child.observes image.project
    observes_overlay := fun image => child.observes_overlay image.project
    memory_effect := fun {image} => child.memory_effect (r := image.project)
    platform := fun {image} => child.platform (r := image.project)
  }

theorem child_path {sha : Bool} {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (Crypto.BlsFp2AddStandard.X86_64.family sha (childBase sha base)) a s events t) :
    LinkedReplay (family sha base) a s events t := by
  induction run with
  | nil s => exact .nil s
  | @step s t image i later data live fetched form seen grants _ ih =>
    exact .step (r := ImageId.child image) live fetched form seen grants ih

private theorem wrapper_observes {i : Instr} (known : LocalForm i) (s : Cpu) (sha : Bool) (base : Val) :
    (family sha base).observes .wrapper s i = dataAccesses s i := by
  cases known with
  | select _ _ _ _ _ exactOp => subst i; rfl
  | selectRegister _ _ _ _ exactOp => subst i; rfl
  | scalar scalarOp =>
    obtain ⟨op, width⟩ := i
    obtain ⟨form, shape⟩ := scalarOp
    change op = form.op at shape
    subst op
    cases form <;> rfl

theorem wrapper_path {sha : Bool} {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Replay (bytes sha) base a s ops events t) :
    LinkedReplay (family sha base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (r := ImageId.wrapper) live fetched (.wrapper form)
      ((wrapper_observes form _ sha base).trans seen) grants ih

theorem fragments (sha : Bool) :
    checkFragment (bytes sha) 0 enter = true ∧
      decodeAt (bytes sha) 13 = some (branch sha 13) ∧
      checkFragment (bytes sha) 18 (args 96 4) = true ∧
      decodeAt (bytes sha) 31 = some (branch sha 31) ∧
      checkFragment (bytes sha) 36 (args 192 7) = true ∧
      decodeAt (bytes sha) 58 = some (branch sha 58) ∧
      checkFragment (bytes sha) 63 leave = true := by
  cases sha <;> decide +kernel

theorem wrapper_segment {sha : Bool} {base : Val} {s : Cpu} {a : Authority}
    {off : Nat} {ops : List Instr} (check : checkFragment (bytes sha) off ops = true)
    (here : s.rip = base + BitVec.ofNat 64 off) (image : loaded (bytes sha) base s)
    (authority : CodeAuthority (bytes sha) base a) (grants : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    ∃ trace, Replay (bytes sha) base a s ops trace (execute ops s) ∧
      LinkedReplay (family sha base) a s trace (execute ops s) := by
  obtain ⟨trace, actual⟩ := fragment_replay check here image authority grants live
  exact ⟨trace, actual, wrapper_path actual⟩

def callEvent (sha : Bool) (off : Nat) (s : Cpu) : Event :=
  (s.rip, branch sha off, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

theorem branch_segment {sha : Bool} {base : Val} {s : Cpu} {a : Authority} {off : Nat}
    (here : s.rip = base + BitVec.ofNat 64 off) (site : off = 13 ∨ off = 31 ∨ off = 58)
    (image : loaded (bytes sha) base s) (live : s.ms = none)
    (grants : PermittedAccesses a s (branch sha off) (callEvent sha off s).2.2) :
    LinkedReplay (family sha base) a s [callEvent sha off s] (step (branch sha off) s) := by
  have fits : off < 2^64 := by rcases site with rfl | rfl | rfl <;> decide
  have checked : decodeAt (bytes sha) off = some (branch sha off) := by
    rcases site with rfl | rfl | rfl
    · exact (fragments sha).2.1
    · exact (fragments sha).2.2.2.1
    · exact (fragments sha).2.2.2.2.2.1
  exact .step (r := ImageId.wrapper) live (fetch_loaded image here fits checked) (.call _) rfl grants (.nil _)

end Crypto.BlsFp6AddStandard.X86_64
