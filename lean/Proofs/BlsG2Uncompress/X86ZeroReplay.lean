import Proofs.BlsG2Uncompress.X86OneReplay

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image wrapper_observations_length)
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
private theorem zero_start_public (site : ZeroSite) (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (samePc : a.rip = b.rip) : observations (zeroStart site) a = observations (zeroStart site) b := by
  simp (config := {decide := true}) [zeroStart, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, liveA, liveB,
    Cpu.setReg, Cpu.setRip, Ea.offset, samePc]

theorem zero_observations_public (site : ZeroSite) (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (samePc : a.rip = b.rip) (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp) :
    observations (zeroCode site) a = observations (zeroCode site) b := by
  let a' := execute (zeroStart site) a
  let b' := execute (zeroStart site) b
  have readyA := zero_start site a liveA
  have readyB := zero_start site b liveB
  rw [zeroCode, observations_append, observations_append, zero_start_public site a b liveA liveB samePc]
  congr 1
  apply zero_events_public
  · exact readyA.2.2.2.1
  · exact readyB.2.2.2.1
  · exact readyA.2.1
  · exact readyB.2.1
  · rw [readyA.2.2.2.2, readyB.2.2.2.2, samePc]
  · rw [readyA.1, readyB.1, sameOutput, sameStack]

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
theorem zero_replay_frame (site : ZeroSite) (s : Cpu) (live : s.ms = none) :
    (execute (zeroCode site) s).regs.get .rsp = s.regs.get .rsp ∧
      (execute (zeroCode site) s).regs.get .rbp = s.regs.get .rbp := by
  let mid := execute (zeroStart site) s
  have ready := zero_start site s live
  have start : mid.regs.get .rsp = s.regs.get .rsp ∧ mid.regs.get .rbp = s.regs.get .rbp := by
    let prepared := {s with regs := s.regs.set .rcx (s.regs.get (zeroBase site) + BitVec.ofNat 64 site.offset), rip := s.rip + BitVec.ofNat 64 (zeroLength site)}
    have prepare : step ⟨.lea .q .rcx {base := some (zeroBase site), disp := BitVec.ofNat 64 site.offset}, zeroLength site⟩ s = prepared :=
      Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx (zeroBase site) _ (zeroLength site) live
    change (execute (zeroStart site) s).regs.get .rsp = _ ∧ (execute (zeroStart site) s).regs.get .rbp = _
    simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
      Crypto.HMACSHA256.X86_64.xor_accumulator _ (show prepared.ms = none from live)]
    simp (config := {decide := true}) [prepared, Regs.get_set_ne]
  have finish := zero_words_frame site.words mid ready.2.2.2.1 ready.2.1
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

theorem profile_paired_zero_linked (fast : Bool) (site : ZeroSite) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 (zeroOffset site)) (pcB : b.rip = base + BitVec.ofNat 64 (zeroOffset site))
    (imageA : loaded (instructions fast) base a) (imageB : loaded (instructions fast) base b)
    (entryA : CodeAuthority (instructions fast) base rightsA) (entryB : CodeAuthority (instructions fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none) (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (grantsA : DataGrants rightsA (zeroCode site) a) (grantsB : DataGrants rightsB (zeroCode site) b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (zeroCode site) a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (zeroCode site) b) ∧
      loaded (instructions fast) base (execute (zeroCode site) a) ∧ loaded (instructions fast) base (execute (zeroCode site) b) ∧ events.length = (zeroCode site).length := by
  obtain ⟨ea, runA⟩ := wrapper_replay_image (zero_checked fast site) pcA imageA entryA grantsA (zero_replay_live site a liveA)
  obtain ⟨eb, runB⟩ := wrapper_replay_image (zero_checked fast site) pcB imageB entryB grantsB (zero_replay_live site b liveB)
  have same : ea = eb := by
    rw [replay_observes runA, replay_observes runB,
      zero_observations_public site a b liveA liveB (pcA.trans pcB.symm) sameStack sameOutput]
  exact ⟨ea, profile_wrapper_linked runA, same ▸ profile_wrapper_linked runB,
    (profile_wrapper_linked runA).keeps_code ⟨entryA.code, entryA.separate⟩ imageA, (profile_wrapper_linked runB).keeps_code ⟨entryB.code, entryB.separate⟩ imageB, by rw [replay_observes runA, wrapper_observations_length]⟩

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

private theorem zero_setup_empty (site : ZeroSite) (s : Cpu) (live : s.ms = none) {e : Crypto.X86_64.Event}
    (seen : e ∈ observations (zeroStart site) s) : e.2.2 = [] := by
  simp (config := {decide := true}) [zeroStart, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Cpu.setReg, Cpu.setRip, Ea.offset] at seen ⊢
  rcases seen with rfl | rfl <;> rfl

theorem zero_grants (site : ZeroSite) (rights : Authority) (s : Cpu) (live : s.ms = none)
    (writable : ∀ i < site.words, ∀ p, Crypto.X86_64.DataByte
      ⟨true, site.dest (s.regs.get .rbp) (s.regs.get .rsp) + BitVec.ofNat 64 (8 * i), 8⟩ p →
      X86.canonical p = true ∧ rights.writable p) : DataGrants rights (zeroCode site) s := by
  apply grants_from_events
  · intro e seen a belongs p hit
    rw [zeroCode, observations_append, List.mem_append] at seen
    rcases seen with setup | writes
    · rw [zero_setup_empty site s live setup] at belongs
      cases belongs
    · let mid := execute (zeroStart site) s
      have ready := zero_start site s live
      obtain ⟨i, fits, relation⟩ := zero_word_accesses site.words mid ready.2.2.2.1 ready.2.1 writes belongs
      rw [relation, ready.1] at hit ⊢
      exact writable i fits p hit
  · exact checked_supported (zero_checked false site)

#print axioms zero_observations_public
#print axioms zero_replay_frame
#print axioms zero_replay_pc
#print axioms zero_replay_live
#print axioms profile_paired_zero_linked
#print axioms zero_grants

end Crypto.BlsG2Uncompress.X86_64
