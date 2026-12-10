import Proofs.Ed25519FeMul.X86Composition
import Proofs.X25519Mul.X86Native

namespace Crypto.Ed25519.FeMul.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append Replay CodeAuthority loaded checkFragment fragment_replay)
open Crypto.X25519.Mul.X86_64 (pure_grants no_data add_grant)

set_option maxRecDepth 32768 in
theorem path_checked : checkFragment instructions 0 program = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem program_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (permissions : Crypto.X25519.Mul.X86_64.Grants a (execute argumentPermutation s))
    (left : Crypto.X25519.Mul.X86_64.SpanOutside ((execute argumentPermutation s).regs.get .rsi)
      (Crypto.X25519.Mul.X86_64.stackBase (execute argumentPermutation s)))
    (right : Crypto.X25519.Mul.X86_64.SpanOutside ((execute argumentPermutation s).regs.get .rdx)
      (Crypto.X25519.Mul.X86_64.stackBase (execute argumentPermutation s))) :
    DataGrants a program s := by
  let t := execute argumentPermutation s
  let q := execute sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] t)
  have tLive : t.ms = none := (permutation_facts s live).2.2.1
  have old := Crypto.X25519.Mul.X86_64.program_grants a t tLive permissions left right
  have old_code : Crypto.X25519.Mul.X86_64.program = [Crypto.X25519.Mul.X86_64.reserve] ++
      sharedBody ++ Crypto.X25519.Mul.X86_64.exit := by rfl
  rw [old_code] at old
  simp only [List.append_assoc, data_grants_append, execute_append] at old
  have commute := reserve_permutation s live
  simp only [execute_append] at commute
  have code : program = [Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation ++
      sharedBody ++ [zeroStatus] ++ Crypto.X25519.Mul.X86_64.exit := by rfl
  obtain ⟨_, sp, active⟩ := before_exit t tLive left right
  have zero := zero_status q active
  have statusLive : (step zeroStatus q).ms = none := zero.2.1
  have restored := Crypto.X25519.Mul.X86_64.restore_effect (step zeroStatus q) statusLive
  have link : (step Crypto.X25519.Mul.X86_64.restore (step zeroStatus q)).regs.get .rsp = t.regs.get .rsp := by
    rw [restored]
    simp only [Regs.get_set_same, zero.2.2.1]
    exact sp
  rw [code]
  simp only [List.append_assoc, data_grants_append, execute_append]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact no_data rfl trivial
  · apply pure_grants
    intro i hit u
    simp only [argumentPermutation, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl <;> rfl
  · rw [commute]
    exact old.2.1
  · exact no_data rfl trivial
  · rw [commute]
    change DataGrants a ([Crypto.X25519.Mul.X86_64.restore] ++ [returnInstr]) (step zeroStatus q)
    rw [data_grants_append]
    refine ⟨no_data rfl trivial, ?_⟩
    rw [show execute [Crypto.X25519.Mul.X86_64.restore] (step zeroStatus q) =
      step Crypto.X25519.Mul.X86_64.restore (step zeroStatus q) from rfl]
    apply add_grant (event := ⟨false, (step Crypto.X25519.Mul.X86_64.restore (step zeroStatus q)).regs.get .rsp, 8⟩) rfl
    · rw [link]; exact permissions.link
    · trivial

theorem native_trace {a : Authority} {base : Val} (s : Cpu) (pc : s.rip = base)
    (ready : s.ms = none) (code : loaded instructions base s)
    (codeRights : CodeAuthority instructions base a)
    (dataRights : Crypto.X25519.Mul.X86_64.Grants a (execute argumentPermutation s))
    (left : Crypto.X25519.Mul.X86_64.SpanOutside ((execute argumentPermutation s).regs.get .rsi)
      (Crypto.X25519.Mul.X86_64.stackBase (execute argumentPermutation s)))
    (right : Crypto.X25519.Mul.X86_64.SpanOutside ((execute argumentPermutation s).regs.get .rdx)
      (Crypto.X25519.Mul.X86_64.stackBase (execute argumentPermutation s)))
    (canonical : canonical ((execute argumentPermutation s).mem.readSize .q
      ((execute argumentPermutation s).regs.get .rsp)) = true)
    (linkOutside : ∀ i : Fin 8, 32 ≤ (((execute argumentPermutation s).regs.get .rsp +
      BitVec.ofNat 64 i.val - (execute argumentPermutation s).regs.get .rdi)).toNat) :
    ∃ events, Replay instructions base a s program events (execute program s) :=
  fragment_replay path_checked (by simpa using pc) code codeRights
    (program_grants a s ready dataRights left right)
    (serial_effect s ready left right canonical linkOutside).2.2.2.2

end Crypto.Ed25519.FeMul.X86_64
