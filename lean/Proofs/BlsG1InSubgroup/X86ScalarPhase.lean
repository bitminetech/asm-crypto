import Proofs.BlsG1InSubgroup.X86ArgumentTrace
import Proofs.BlsG1InSubgroup.X86ScalarChild

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsG1Mul.Standard.X86_64 (ScalarResult linked_weaken clipped_subset)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 16000

def scalarSetupEvents (adx again : Bool) (s : Cpu) : List Event :=
  wrapperEvents (scalarArgs again) s ++ [wrapperCallEvent adx (scalarSite again) (execute (scalarArgs again) s)]

@[simp] theorem wrapper_events_length (code : List Instr) (s : Cpu) :
    (wrapperEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp [wrapperEvents,ih]

@[simp] theorem scalar_setup_count (adx again : Bool) (s : Cpu) :
    (scalarSetupEvents adx again s).length = 4 := by
  cases again <;> simp [scalarSetupEvents,scalarArgs]

structure AtScalar {adx : Bool} {base : Val} (c : Invocation adx base) (again : Bool) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (scalarSetupOffset again)
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64
  point : s.regs.get .rbx = c.cpu.regs.get .rdi

theorem Invocation.scalar_pc {adx : Bool} {base : Val} (c : Invocation adx base) :
    canonical (base + BitVec.ofInt 64 (scalarTarget adx)) = true := by
  cases adx
  · have bound : 0 < byteLength ((linkedFamily false base).bytes (.scalarStandard .main)) := by
      change 0 < byteLength Crypto.BlsG1MulProfileImage.x86Instructions
      decide +kernel
    have atChild := ((c.code_rights (.scalarStandard .main)).code 0 bound).1
    change canonical (base + BitVec.ofInt 64 (scalarTarget false) + 0#64) = true at atChild
    simpa only [BitVec.add_zero] using atChild
  · have bound : 0 < byteLength ((linkedFamily true base).bytes (.scalarADX .main)) := by
      change 0 < byteLength Crypto.BlsG1MulProfileImage.x86ADXInstructions
      decide +kernel
    have atChild := ((c.code_rights (.scalarADX .main)).code 0 bound).1
    change canonical (base + BitVec.ofInt 64 (scalarTarget true) + 0#64) = true at atChild
    simpa only [BitVec.add_zero] using atChild

theorem Invocation.nested_write {adx : Bool} {base : Val} (c : Invocation adx base) {s : Cpu}
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64) :
    ∀ j < 8, let p := s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j
       canonical p = true ∧ c.clipped.writable p := by
  intro j fit
  simp only [nested_link_base stack]
  have valid : (ownedStack c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide)
  have region : nestedLink c.cpu = Crypto.BlsFp12Conjugate.slice (ownedStack c.cpu) 1880 8 := by
    simp [nestedLink, ownedStack, Crypto.BlsFp12Conjugate.slice]
  rw [region]
  have sliceValid : (Crypto.BlsFp12Conjugate.slice (ownedStack c.cpu) 1880 8).Valid :=
    slice_valid _ _ _ valid (by change 1880+8 ≤ 2280; decide) (by decide)
  apply c.stack_write
  exact slice_inside _ _ _ valid (by change 1880+8 ≤ 2280; decide) (by decide) _
    (caller_region_contains_offset _ sliceValid j fit)

theorem scalar_setup_public {adx again : Bool} {base : Val} {a b : Invocation adx base}
    {s t : Cpu} (left : AtScalar a again s) (right : AtScalar b again t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    scalarSetupEvents adx again s = scalarSetupEvents adx again t := by
  have pa := scalar_arguments again adx base s left.live left.pc
  have pb := scalar_arguments again adx base t right.live right.pc
  unfold scalarSetupEvents wrapperCallEvent
  rw [scalar_arguments_public again (left.pc.trans right.pc.symm) left.live right.live,
    pa.stack,pb.stack,pa.pc,pb.pc,stack]

theorem scalar_setup {adx again : Bool} {base : Val} (c : Invocation adx base)
    {s : Cpu} (stage : AtScalar c again s)
    (mapped : loaded (wrapperBytes adx) base s) :
    LinkedReplay (linkedFamily adx base) c.clipped s (scalarSetupEvents adx again s)
      (scalarEntry adx again s) ∧ ScalarEntry adx again base s (scalarEntry adx again s) := by
  refine ⟨scalar_setup_and_call adx again stage.pc stage.live mapped (c.code_rights .wrapper)
    (scalar_arguments_data again s c.clipped) (c.nested_write stage.stack), ?_⟩
  exact scalar_entry adx again base s stage.live stage.pc c.scalar_pc

namespace StandardScalar

theorem retire_child_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : Crypto.BlsG1Mul.Standard.X86_64.Call (pointBase base))
    (right : Crypto.BlsG1Mul.Standard.X86_64.Call (pointBase base))
    (entryLeft : left.cpu = s) (entryRight : right.cpu = t)
    (rightsLeft : left.authority = a) (rightsRight : right.authority = b)
    (same : Crypto.BlsG1Mul.Standard.X86_64.ScalarPublic s t) (p q : G1 Fp)
    (ps : pointValue (byteView s.mem) (s.regs.get .rdi) = coordinates p)
    (pt : pointValue (byteView t.mem) (t.regs.get .rdi) = coordinates q) :
    ∃ x y events, LinkedReplay (linkedFamily false base) a s events x ∧
      LinkedReplay (linkedFamily false base) b t events y ∧
      ScalarResult s x (scalarValue s p) ∧ ScalarResult t y (scalarValue t q) ∧
      events.length = scalarCount false := by
  subst s t a b
  obtain ⟨x,y,events,runA,runB,resultA,resultB,count⟩ := standard_scalar_pair left.serial right.serial same p q ps pt
  exact ⟨x,y,events,linked_weaken (clipped_subset _ _ _) runA,
    linked_weaken (clipped_subset _ _ _) runB,resultA,resultB,count⟩

#print axioms retire_child_pair
end StandardScalar


namespace ADXScalar

theorem retire_child_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : Crypto.BlsG1Mul.Standard.X86_64.ADX.Call (pointBase base))
    (right : Crypto.BlsG1Mul.Standard.X86_64.ADX.Call (pointBase base))
    (entryLeft : left.cpu = s) (entryRight : right.cpu = t)
    (rightsLeft : left.authority = a) (rightsRight : right.authority = b)
    (same : Crypto.BlsG1Mul.Standard.X86_64.ScalarPublic s t) (p q : G1 Fp)
    (ps : pointValue (byteView s.mem) (s.regs.get .rdi) = coordinates p)
    (pt : pointValue (byteView t.mem) (t.regs.get .rdi) = coordinates q) :
    ∃ x y events, LinkedReplay (linkedFamily true base) a s events x ∧
      LinkedReplay (linkedFamily true base) b t events y ∧
      ScalarResult s x (scalarValue s p) ∧ ScalarResult t y (scalarValue t q) ∧
      events.length = scalarCount true := by
  subst s t a b
  obtain ⟨x,y,events,runA,runB,resultA,resultB,count⟩ := adx_scalar_pair left.serial right.serial same p q ps pt
  exact ⟨x,y,events,linked_weaken (clipped_subset _ _ _) runA,
    linked_weaken (clipped_subset _ _ _) runB,resultA,resultB,count⟩

#print axioms retire_child_pair
end ADXScalar

#print axioms scalar_setup
#print axioms scalar_setup_public

end Crypto.BlsG1InSubgroup.X86_64
