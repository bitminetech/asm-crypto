import Proofs.BlsG1Uncompress.X86OneReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append saveWord)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations observations_append replay_observes)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp12CyclotomicPow.X86_64 (zeroWord zero_word zero_prefix)

private theorem zero_word_events (s : Cpu) (live : s.ms = none) :
    observations zeroWord s = [(s.rip, saveWord .rcx 0 .rax 3, [⟨true, s.regs.get .rcx, 8⟩]),
      (s.rip + 3#64, ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩, [])] := by
  have store : step (saveWord .rcx 0 .rax 3) s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax), rip := s.rip + 3#64} := by
    simpa [saveWord, Crypto.ChaCha20.X86_64.fromReg] using
      Crypto.HKDFSHA256.X86_64.store_reg s .rcx .rax 0#64 3 live
  simp only [zeroWord, observations]
  rw [store]
  simp [saveWord, Crypto.ChaCha20.X86_64.fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

private theorem zero_events_public (n : Nat) (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (zeroA : a.regs.get .rax = 0#64) (zeroB : b.regs.get .rax = 0#64)
    (samePc : a.rip = b.rip) (sameDst : a.regs.get .rcx = b.regs.get .rcx) :
    observations (List.replicate n zeroWord).flatten a = observations (List.replicate n zeroWord).flatten b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, observations_append]
    rw [zero_word_events a liveA, zero_word_events b liveB, samePc, sameDst]
    congr 1
    apply ih (execute zeroWord a) (execute zeroWord b)
    · rw [zero_word a liveA zeroA]; exact liveA
    · rw [zero_word b liveB zeroB]; exact liveB
    · rw [zero_word a liveA zeroA]; simpa [Regs.get_set_ne] using zeroA
    · rw [zero_word b liveB zeroB]; simpa [Regs.get_set_ne] using zeroB
    · rw [zero_word a liveA zeroA, zero_word b liveB zeroB]; simp [samePc]
    · rw [zero_word a liveA zeroA, zero_word b liveB zeroB]; simp [sameDst]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem zero_start_public (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (samePc : a.rip = b.rip) : observations zeroStart a = observations zeroStart b := by
  simp (config := {decide := true}) [zeroStart, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, liveA, liveB,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.readOperand, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_assoc, samePc]

theorem zero_observations_public (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (samePc : a.rip = b.rip) (sameOutput : a.regs.get .rbp = b.regs.get .rbp) :
    observations zeroCode a = observations zeroCode b := by
  let a' := execute zeroStart a
  let b' := execute zeroStart b
  have readyA := zero_start a liveA
  have readyB := zero_start b liveB
  rw [zeroCode, observations_append, observations_append, zero_start_public a b liveA liveB samePc]
  congr 1
  apply zero_events_public
  · exact readyA.2.2.2.1
  · exact readyB.2.2.2.1
  · exact readyA.2.1
  · exact readyB.2.1
  · rw [readyA.2.2.2.2, readyB.2.2.2.2, samePc]
  · rw [readyA.1, readyB.1, sameOutput]

private theorem zero_words_frame (n : Nat) (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) :
    let out := execute (List.replicate n zeroWord).flatten s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp := by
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
    have firstBp : mid.regs.get .rbp = s.regs.get .rbp := by
      change (execute zeroWord s).regs.get .rbp = _
      rw [effect]; simp [Regs.get_set_ne]
    exact ⟨sp.trans firstSp, bp.trans firstBp⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem zero_replay_frame (s : Cpu) (live : s.ms = none) :
    (execute zeroCode s).regs.get .rsp = s.regs.get .rsp ∧
      (execute zeroCode s).regs.get .rbp = s.regs.get .rbp := by
  let mid := execute zeroStart s
  have ready := zero_start s live
  have start : mid.regs.get .rsp = s.regs.get .rsp ∧ mid.regs.get .rbp = s.regs.get .rbp := by
    let prepared := {s with regs := s.regs.set .rcx (s.regs.get .rbp + 96#64), rip := s.rip + 4#64}
    have prepare : step ⟨.lea .q .rcx {base := some .rbp, disp := 96#64}, 4⟩ s = prepared :=
      Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx .rbp 96#64 4 live
    change (execute zeroStart s).regs.get .rsp = _ ∧ (execute zeroStart s).regs.get .rbp = _
    simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
      Crypto.HMACSHA256.X86_64.xor_accumulator _ (show prepared.ms = none from live)]
    simp (config := {decide := true}) [prepared, Regs.get_set_ne]
  have finish := zero_words_frame 6 mid ready.2.2.2.1 ready.2.1
  rw [zeroCode, execute_append]
  exact ⟨finish.1.trans start.1, finish.2.trans start.2⟩

theorem zero_replay_pc (s : Cpu) (live : s.ms = none) : (execute zeroCode s).rip = s.rip + 48#64 := by
  have ready := zero_start s live
  have final := zero_prefix (execute zeroStart s) ready.2.2.2.1 ready.2.1 6
  rw [zeroCode, execute_append, final.2.2.2.2, ready.2.2.2.2, BitVec.add_assoc]
  rfl

theorem zero_replay_live (s : Cpu) (live : s.ms = none) : (execute zeroCode s).ms = none := by
  have ready := zero_start s live
  have final := zero_prefix (execute zeroStart s) ready.2.2.2.1 ready.2.1 6
  rw [zeroCode, execute_append]
  exact final.2.2.2.1

theorem paired_zero_linked {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0xe2#64) (pcB : b.rip = base + 0xe2#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (grantsA : DataGrants rightsA zeroCode a) (grantsB : DataGrants rightsB zeroCode b) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute zeroCode a) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute zeroCode b) ∧
      loaded x86Instructions base (execute zeroCode a) ∧ loaded x86Instructions base (execute zeroCode b) := by
  obtain ⟨ea, runA⟩ := wrapper_replay zero_checked pcA imageA entryA grantsA (zero_replay_live a liveA)
  obtain ⟨eb, runB⟩ := wrapper_replay zero_checked pcB imageB entryB grantsB (zero_replay_live b liveB)
  have same : ea = eb := by
    rw [replay_observes runA, replay_observes runB,
      zero_observations_public a b liveA liveB (pcA.trans pcB.symm) sameOutput]
  exact ⟨ea, replay_linked runA, same ▸ replay_linked runB,
    replay_preserves_image runA imageA entryA, replay_preserves_image runB imageB entryB⟩

private theorem zero_word_accesses (n : Nat) (s : Cpu) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) {e : Crypto.X86_64.Event} {a : Crypto.ARM64.Imported.DataAccess}
    (seen : e ∈ observations (List.replicate n zeroWord).flatten s) (belongs : a ∈ e.2.2) :
    ∃ i < n, a = ⟨true, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction n generalizing s with
  | zero => simp [observations] at seen
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, observations_append, List.mem_append] at seen
    rcases seen with first | later
    · rw [zero_word_events s live] at first
      simp only [List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl
      · obtain rfl := List.mem_singleton.mp belongs
        exact ⟨0, by omega, by simp⟩
      · cases belongs
    · let mid := execute zeroWord s
      have effect := zero_word s live zero
      have ready : mid.ms = none := by change (execute zeroWord s).ms = none; rw [effect]; exact live
      have value : mid.regs.get .rax = 0#64 := by
        change (execute zeroWord s).regs.get .rax = 0#64
        rw [effect]; simpa [Regs.get_set_ne] using zero
      obtain ⟨i, fit, relation⟩ := ih mid ready value later
      have next : mid.regs.get .rcx = s.regs.get .rcx + 8#64 := by
        change (execute zeroWord s).regs.get .rcx = _
        rw [effect]; simp
      refine ⟨i + 1, by omega, ?_⟩
      rw [relation, next, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 + 8 * i = 8 * (i + 1) by omega]

private theorem zero_setup_empty (s : Cpu) (live : s.ms = none) {e : Crypto.X86_64.Event}
    (seen : e ∈ observations zeroStart s) : e.2.2 = [] := by
  simp (config := {decide := true}) [zeroStart, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.readOperand, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_assoc] at seen ⊢
  rcases seen with rfl | rfl <;> rfl

theorem zero_grants (rights : Authority) (s : Cpu) (live : s.ms = none)
    (writable : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
      ⟨true, s.regs.get .rbp + 96#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rights.writable p) : DataGrants rights zeroCode s := by
  apply grants_from_events
  · intro e seen a belongs p hit
    rw [zeroCode, observations_append, List.mem_append] at seen
    rcases seen with setup | writes
    · rw [zero_setup_empty s live setup] at belongs
      cases belongs
    · let mid := execute zeroStart s
      have ready := zero_start s live
      obtain ⟨i, fits, relation⟩ := zero_word_accesses 6 mid ready.2.2.2.1 ready.2.1 writes belongs
      rw [relation, ready.1] at hit ⊢
      exact writable i fits p hit
  · exact checked_supported zero_checked

end Crypto.BlsG1Uncompress.X86_64
