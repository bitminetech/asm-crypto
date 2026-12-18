import Proofs.BlsAggregate.X86Setup

namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.BlsAggregate.Image
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord copy_one_effect zeroWord zero_word zero_prefix)

set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

theorem one_setup_frame (r : GPR) (protectedReg : r = .rbp ∨ r = .r12 ∨ r = .r13) (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    let out := execute site.setup s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get r = s.regs.get r ∧
      out.rip = s.rip + BitVec.ofNat 64 (7 + site.target.len) := by
  rcases protectedReg with rfl | rfl | rfl <;> cases site <;> simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset,
    execute, Crypto.Poly1305.X86_64.leaWord, Crypto.ChaCha20.X86_64.fromReg, X86.step, Cpu.stopped,
    live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc, pc, x86OneDelta]

private theorem copy_words_frame (r : GPR) (protectedReg : r = .rbp ∨ r = .r12 ∨ r = .r13) (n : Nat) (s : Cpu) (live : s.ms = none) :
    let out := execute ((List.range n).map copyOneWord).flatten s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get r = s.regs.get r ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 (if n = 0 then 0 else 8 * n - 2) := by
  induction n with
  | zero => simp [execute, live]
  | succ n ih =>
    let mid := execute ((List.range n).map copyOneWord).flatten s
    obtain ⟨sp, bp, running, pc⟩ := ih
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change (execute (copyOneWord n) mid).regs.get .rsp = _ ∧
      (execute (copyOneWord n) mid).regs.get r = _ ∧ (execute (copyOneWord n) mid).ms = _ ∧
      (execute (copyOneWord n) mid).rip = _
    rw [copy_one_effect mid n running]
    refine ⟨?_, ?_, running, ?_⟩
    · simpa [Regs.get_set_ne] using sp
    · rcases protectedReg with rfl | rfl | rfl <;> simpa [Regs.get_set_ne] using bp
    · change mid.rip + BitVec.ofNat 64 (2 * (if n = 0 then 3 else 4)) = _
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
      by_cases h : n = 0 <;> simp [h]
      congr 1
      omega

theorem one_replay_frame (r : GPR) (protectedReg : r = .rbp ∨ r = .r12 ∨ r = .r13) (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    let out := execute site.code s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get r = s.regs.get r ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 (7 + site.target.len + 46) := by
  let mid := execute site.setup s
  have ready := setup_one site base s live pc
  have start := one_setup_frame r protectedReg site base s live pc
  have finish := copy_words_frame r protectedReg 6 mid ready.live
  rw [OneSite.code, execute_append]
  exact ⟨finish.1.trans start.1, finish.2.1.trans start.2.1, finish.2.2.1, by
    rw [finish.2.2.2, start.2.2, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl⟩

private theorem zero_words_frame (r : GPR) (protectedReg : r = .rbp ∨ r = .r12 ∨ r = .r13) (n : Nat) (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) :
    let out := execute (List.replicate n zeroWord).flatten s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get r = s.regs.get r := by
  induction n generalizing s with
  | zero => simp [execute]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, execute_append]
    let mid := execute zeroWord s
    have effect := zero_word s live zero
    have ready : mid.ms = none := by change (execute zeroWord s).ms = none; rw [effect]; exact live
    have value : mid.regs.get .rax = 0#64 := by
      change (execute zeroWord s).regs.get .rax = _
      rw [effect]; simpa [Regs.get_set_ne] using zero
    obtain ⟨sp, bp⟩ := ih mid ready value
    have firstSp : mid.regs.get .rsp = s.regs.get .rsp := by
      change (execute zeroWord s).regs.get .rsp = _
      rw [effect]; simp [Regs.get_set_ne]
    have firstBp : mid.regs.get r = s.regs.get r := by
      change (execute zeroWord s).regs.get r = _
      rw [effect]; rcases protectedReg with rfl | rfl | rfl <;> simp [Regs.get_set_ne]
    exact ⟨sp.trans firstSp, bp.trans firstBp⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem zero_replay_frame (r : GPR) (protectedReg : r = .rbp ∨ r = .r12 ∨ r = .r13) (site : ZeroSite) (s : Cpu) (live : s.ms = none) :
    (execute (zeroCode site) s).regs.get .rsp = s.regs.get .rsp ∧
      (execute (zeroCode site) s).regs.get r = s.regs.get r := by
  let mid := execute (zeroStart site) s
  have ready := zero_start site s live
  have start : mid.regs.get .rsp = s.regs.get .rsp ∧ mid.regs.get r = s.regs.get r := by
    let prepared := {s with regs := s.regs.set .rcx (s.regs.get (zeroBase site) + BitVec.ofNat 64 site.offset), rip := s.rip + BitVec.ofNat 64 (zeroLength site)}
    have prepare : X86.step ⟨.lea .q .rcx {base := some (zeroBase site), disp := BitVec.ofNat 64 site.offset}, zeroLength site⟩ s = prepared :=
      Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx (zeroBase site) _ (zeroLength site) live
    change (execute (zeroStart site) s).regs.get .rsp = _ ∧ (execute (zeroStart site) s).regs.get r = _
    simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
      Crypto.HMACSHA256.X86_64.xor_accumulator _ (show prepared.ms = none from live)]
    rcases protectedReg with rfl | rfl | rfl <;> simp (config := {decide := true}) [prepared, Regs.get_set_ne]
  have finish := zero_words_frame r protectedReg site.words mid ready.2.2.2.1 ready.2.1
  rw [zeroCode, execute_append]
  exact ⟨finish.1.trans start.1, finish.2.trans start.2⟩

theorem zero_replay_pc (site : ZeroSite) (s : Cpu) (live : s.ms = none) : (execute (zeroCode site) s).rip = s.rip + BitVec.ofNat 64 (zeroLength site + 2 + 7 * site.words) := by
  have ready := zero_start site s live
  have final := zero_prefix (execute (zeroStart site) s) ready.2.2.2.1 ready.2.1 site.words
  rw [zeroCode, execute_append, final.2.2.2.2, ready.2.2.2.2, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem zero_replay_live (site : ZeroSite) (s : Cpu) (live : s.ms = none) : (execute (zeroCode site) s).ms = none := by
  have ready := zero_start site s live
  have final := zero_prefix (execute (zeroStart site) s) ready.2.2.2.1 ready.2.1 site.words
  rw [zeroCode, execute_append]
  exact final.2.2.2.1

#print axioms one_setup_frame
#print axioms one_replay_frame
#print axioms zero_replay_frame
#print axioms zero_replay_pc
#print axioms zero_replay_live

end Crypto.BlsAggregate.X86_64
