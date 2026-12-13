import Proofs.ChaCha20.X86LinkedExecution
import Proofs.ChaCha20.X86BlockLocality

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm DataByte ObservedByte MemoryEffect ReadsAgree)
open Crypto.HMACSHA256.X86_64 (LocalInstruction localAccesses local_memory_effect)

def wrapperOp : (i : Instr) → Option (PLift (LocalInstruction i))
  | ⟨.mov sz dst src, _⟩ => some ⟨.scalar ⟨.mov sz dst src, rfl⟩⟩
  | ⟨.lea sz dst src, _⟩ => some ⟨.scalar ⟨.lea sz dst src, rfl⟩⟩
  | ⟨.movx .zero sz .b dst src, _⟩ => some ⟨.scalar ⟨.zeroExtendByte sz dst src, rfl⟩⟩
  | ⟨.push .q (.reg r), _⟩ => some ⟨.scalar ⟨.push r, rfl⟩⟩
  | ⟨.pop .q (.reg r), _⟩ => some ⟨.scalar ⟨.pop r, rfl⟩⟩
  | ⟨.bin k sz dst src, _⟩ => some ⟨.scalar ⟨.bin k sz dst src, rfl⟩⟩
  | ⟨.un .inc sz dst, _⟩ => some ⟨.scalar ⟨.count true sz dst, rfl⟩⟩
  | ⟨.jcc cc disp, _⟩ => some ⟨.scalar ⟨.branch cc disp, rfl⟩⟩
  | ⟨.jmp (.rel disp), _⟩ => some ⟨.scalar ⟨.jump disp, rfl⟩⟩
  | ⟨.call (.rel disp), 5⟩ => some ⟨.call disp rfl⟩
  | ⟨.ret, _⟩ => some ⟨.scalar ⟨.ret, rfl⟩⟩
  | _ => none

theorem wrapper_local (i : Instr) (checked : (wrapperOp i).isSome = true) :
    LocalInstruction i := ((wrapperOp i).get checked).down

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem wrapper_forms :
    (xorCode.map (fun sites => sites.all (fun site => (wrapperOp site.2).isSome))).getD false = true := by
  decide +kernel

theorem decoded_wrapper_form {off : Nat} {i : Instr}
    (decoded : Crypto.Keccak256.instructionAt xorCode off = some i) : (wrapperOp i).isSome = true := by
  unfold Crypto.Keccak256.instructionAt at decoded
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨site, found, selected⟩ := Option.bind_eq_some_iff.mp lookup
  have check := wrapper_forms
  rw [scanned] at check
  have accepts := List.all_eq_true.mp check site (List.mem_of_find?_eq_some found)
  rw [Option.some.inj selected] at accepts
  exact accepts

theorem wrapper_accesses (s : Cpu) (i : Instr) (checked : (wrapperOp i).isSome = true) :
    localAccesses s i = accessed i s := by
  rcases i with ⟨op, len⟩
  rcases wrapper_local _ checked with form | ⟨disp, form⟩ | form | form | form
  · obtain ⟨f, shape⟩ := form
    change op = f.op at shape
    subst op
    rw [Crypto.HMACSHA256.X86_64.scalar_accesses ⟨f, rfl⟩,
      Crypto.X86_64.dataAccesses_forms _ _ ⟨f, rfl⟩]
    cases f <;> rfl
  · cases form
    simp [localAccesses, accessed, accessForms, Crypto.X86_64.AccessForm.eval, Ea.addr, Ea.offset,
      BitVec.sub_eq_add_neg, BitVec.add_comm]
  · cases form; contradiction
  · cases form; contradiction
  · cases form; contradiction

theorem wrapper_memory_effect (i : Instr) (s : Cpu) (other : Mem) (accesses : List DataAccess)
    (checked : (wrapperOp i).isSome = true) (live : s.ms = none)
    (data : accessed i s = some accesses) (reads : ReadsAgree accesses s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte accesses true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {(step i s) with mem := effect.apply other} := by
  have observe : localAccesses s i = some accesses := (wrapper_accesses s i checked).trans data
  have form := wrapper_local i checked
  by_cases direction : s.flags.df = false
  · exact local_memory_effect i s other accesses form live direction observe reads
  · cases form with
    | scalar known =>
      exact Crypto.X86_64.scalar_memory_effect i s other accesses known
        (Crypto.HMACSHA256.X86_64.scalar_accesses known ▸ observe) reads
    | call disp same =>
      subst i
      -- A direct call differs from a scalar instruction only in its link write.
      by_cases valid : canonical (s.rip + 5#64 + disp) = true
      · rw [Crypto.HMACSHA256.X86_64.direct_call s disp live valid,
          Crypto.HMACSHA256.X86_64.direct_call {s with mem := other} disp live valid]
        refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
        intro p hit
        change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some accesses at observe
        cases observe
        exact ⟨⟨true, s.regs.get .rsp - 8#64, 8⟩, List.mem_cons_self, rfl, hit⟩
      · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
          simp [step, Cpu.stopped, live, Cpu.halt, valid, MemoryEffect.apply]
    | copy same => subst i; contradiction
    | clear same => subst i; contradiction
    | select same => subst i; contradiction

theorem wrapper_locality {scope : BorrowScope} (i : Instr) (s : Cpu) (m : Mem) (accesses : List DataAccess)
    (known : (wrapperOp i).isSome = true) (live : s.ms = none) (observe : accessed i s = some accesses)
    (borrowed : KeepsBorrowed scope s.mem.read m.read) (reads : ReadsAgree accesses s.mem m) :
    ∃ out, step i {s with mem := m} = {(step i s) with mem := out} ∧
      KeepsBorrowed scope (step i s).mem.read out.read := by
  obtain ⟨effect, _, memory, overlay⟩ := wrapper_memory_effect i s m accesses known live observe reads
  refine ⟨effect.apply m, overlay, ?_⟩
  rw [memory]
  exact effect.keeps borrowed

end Crypto.ChaCha20.X86_64
