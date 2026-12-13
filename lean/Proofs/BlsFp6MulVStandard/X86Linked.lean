import Proofs.BlsFp6MulVStandard.X86Child
import Proofs.BlsFp6MulVStandard.X86Rotation

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses returnCode)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.BlsFp2MulNrStandard.X86_64 (ImageId Form)
open Crypto.P256.ModAdd.X86_64 (Replay loaded checkFragment fragment_replay DataGrants decodeAt fetch_loaded)
open Crypto.ChaCha20.X86_64 (execute)

def wrapperBytes (sha : Bool) :=
  if sha then Image.x86ShaInstructions else Image.x86Instructions

inductive SegmentId where
  | wrapper
  | child (id : ImageId)

def semantics : SegmentId → ImageId
  | .wrapper => .wrapper
  | .child id => id

def family (sha : Bool) (base : Val) : Family SegmentId :=
  let child := Crypto.BlsFp2MulNrStandard.X86_64.family sha (callee sha base)
  { bytes := fun id => match id with | .wrapper => wrapperBytes sha | .child inner => child.bytes inner
    address := fun id => match id with | .wrapper => base | .child inner => child.address inner
    decoder := fun id => child.decoder (semantics id)
    form := fun id => child.form (semantics id)
    observes := fun id => child.observes (semantics id)
    observes_overlay := fun id => child.observes_overlay (semantics id)
    memory_effect := fun h => child.memory_effect h
    platform := fun h => child.platform h }

abbrev Path (sha : Bool) (base : Val) (a : Authority) := LinkedReplay (family sha base) a

theorem lift_child {sha : Bool} {base : Val} {a b : Authority} {s t : Cpu} {e : List Event}
    (rights : Subset a b)
    (p : LinkedReplay (Crypto.BlsFp2MulNrStandard.X86_64.family sha (callee sha base)) a s e t) :
    Path sha base b s e t := by
  induction p with
  | nil => exact .nil _
  | @step s t id op e data live fetch form observed grants _ ih =>
    exact .step (r := SegmentId.child id) live fetch form observed (permits_weaken rights grants) ih

private theorem wrapper_observes {op : Instr} (h : Crypto.P256.ModAdd.X86_64.LocalForm op) (s : Cpu) :
    Crypto.BlsFp2MulNrStandard.X86_64.observes .wrapper s op = Crypto.P256.ModAdd.X86_64.dataAccesses s op := by
  cases h with
  | select _ _ _ _ _ exactOp => subst op; rfl
  | selectRegister _ _ _ _ exactOp => subst op; rfl
  | scalar scalarOp =>
    obtain ⟨op, width⟩ := op
    obtain ⟨form, shape⟩ := scalarOp
    change op = form.op at shape
    subst op
    cases form <;> rfl

private theorem wrapper_path {sha : Bool} {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (r : Replay (wrapperBytes sha) base a s ops events t) : Path sha base a s events t := by
  induction r with
  | nil => exact .nil _
  | step live fetch form seen grants _ ih =>
    exact .step (r := SegmentId.wrapper) live fetch (.wrapper form) ((wrapper_observes form _).trans seen) grants ih

theorem wrapper_fragment {sha : Bool} {base : Val} {a : Authority} {s t : Cpu}
    {off : Nat} {ops : List Instr} (checked : checkFragment (wrapperBytes sha) off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded (wrapperBytes sha) base s)
    (code : CodeAuthority (wrapperBytes sha) base a) (grants : DataGrants a ops s)
    (value : execute ops s = t) (live : t.ms = none) :
    ∃ e, Replay (wrapperBytes sha) base a s ops e t ∧ Path sha base a s e t := by
  obtain ⟨e, replay⟩ := fragment_replay checked pc image ⟨code.code, code.separate⟩ grants (value.symm ▸ live)
  rw [value] at replay
  exact ⟨e, replay, wrapper_path replay⟩

def phaseOffset : Phase → Nat
  | .high => 36
  | .middle => 215
  | .low => 391

theorem phase_cert (sha : Bool) (kind : Phase) :
    checkFragment (wrapperBytes sha) (phaseOffset kind) (kind.setup ++ copy) = true := by
  cases sha <;> cases kind <;> decide +kernel

theorem fragments (sha : Bool) :
    checkFragment (wrapperBytes sha) 0 prepare = true ∧
    decodeAt (wrapperBytes sha) 31 = some (branch sha) ∧
    checkFragment (wrapperBytes sha) 566 (returnCode 104#64 4) = true := by
  cases sha <;> decide +kernel

theorem wrapper_size (sha : Bool) : Crypto.Keccak256.byteLength (wrapperBytes sha) = 581 := by
  cases sha <;> decide +kernel

def callEvent (sha : Bool) (s : Cpu) : Event :=
  (s.rip, branch sha, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

theorem call_path (sha : Bool) (s : Cpu) {a : Authority} (p : Prepared s (arguments s))
    (image : loaded (wrapperBytes sha) s.rip (arguments s))
    (target : canonical (callee sha s.rip) = true)
    (grant : PermittedAccesses a (arguments s) (branch sha) (callEvent sha (arguments s)).2.2) :
    Path sha s.rip a (arguments s) [callEvent sha (arguments s)] (child sha s) := by
  have seen := fetch_loaded image p.pc (by decide : 31 < 2^64) (fragments sha).2.1
  rw [← call_effect sha s p target]
  cases sha <;> exact .step (r := SegmentId.wrapper) p.live seen (.call _) rfl grant (.nil _)

end Crypto.BlsFp6MulVStandard.X86_64
