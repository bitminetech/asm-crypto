import Proofs.BlsAggregate.X86CaptureTrace
import Proofs.BlsAggregate.X86Prepare

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses execute_append saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (zeroWord zero_word copyOneWord copy_one_effect)
open Crypto.BlsAggregate.Image

theorem events_length (ops : List Instr) (s : Cpu) : (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [parentTrace,List.length_cons,ih]

private def Supported : List Instr → Prop
  | [] => True
  | i :: rest => (∀ state, ∃ ev, localAccesses state i = some ev ∧ observes state i = some ev) ∧ Supported rest

private theorem grants_from_events (ops : List Instr) (rights : Authority) (s : Cpu)
    (accesses : ∀ e ∈ parentTrace ops s, ∀ a ∈ e.2.2, ∀ p,
      Crypto.X86_64.DataByte a p → canonical p = true ∧
        (if a.write then rights.writable p else rights.readable p))
    (supported : Supported ops) :
    DataGrants rights ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨items, observed, obs⟩ := supported.1 s
    refine ⟨⟨items, observed, ?_⟩, ih _ ?_ ?_⟩
    · intro a seen p hit
      exact accesses _ List.mem_cons_self a (by simpa only [obs, Option.getD_some] using seen) p hit
    · intro e hit
      exact accesses e (List.mem_cons_of_mem _ hit)
    · exact supported.2

private theorem copy_word_observations (s : Cpu) (i : Nat) (live : s.ms = none) :
    let off := BitVec.ofNat 64 (8 * i)
    let width := if i = 0 then 3 else 4
    parentTrace (copyOneWord i) s =
      [(s.rip, Crypto.Poly1305.X86_64.loadWord .rax .rcx off width,
        [⟨false, s.regs.get .rcx + off, 8⟩]),
       (s.rip + BitVec.ofNat 64 width, Crypto.Poly1305.X86_64.saveWord .rdx off .rax width,
        [⟨true, s.regs.get .rdx + off, 8⟩])] := by
  simp only [copyOneWord, parentTrace]
  rw [Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ live]
  simp [Crypto.Poly1305.X86_64.loadWord, Crypto.Poly1305.X86_64.saveWord,
    observes, swap, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset,
    Regs.get_set_ne, BitVec.add_comm]

private theorem copy_words_observations (indices : List Nat) (a b : Cpu)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (samePc : a.rip = b.rip)
    (sameSrc : a.regs.get .rcx = b.regs.get .rcx) (sameDst : a.regs.get .rdx = b.regs.get .rdx) :
    parentTrace (indices.map copyOneWord).flatten a = parentTrace (indices.map copyOneWord).flatten b := by
  induction indices generalizing a b with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.flatten_cons, parent_trace_append]
    rw [copy_word_observations a i aliveA, copy_word_observations b i aliveB, samePc, sameSrc, sameDst]
    congr 1
    apply ih (execute (copyOneWord i) a) (execute (copyOneWord i) b)
    · rw [copy_one_effect a i aliveA]; exact aliveA
    · rw [copy_one_effect b i aliveB]; exact aliveB
    · rw [copy_one_effect a i aliveA, copy_one_effect b i aliveB]; simp only [samePc]
    · rw [copy_one_effect a i aliveA, copy_one_effect b i aliveB]; simp [Regs.get_set_ne, sameSrc]
    · rw [copy_one_effect a i aliveA, copy_one_effect b i aliveB]; simp [Regs.get_set_ne, sameDst]



private theorem one_setup_observations (site : OneSite) (a b : Cpu) (liveA : a.ms = none)
    (liveB : b.ms = none) (samePc : a.rip = b.rip) :
    parentTrace site.setup a = parentTrace site.setup b := by
  cases site <;> simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset,
    parentTrace, Crypto.Poly1305.X86_64.leaWord, Crypto.ChaCha20.X86_64.fromReg,
    observes, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    X86.step, Cpu.stopped, liveA, liveB, Cpu.setReg, Cpu.setRip,
    Ea.offset, BitVec.add_assoc, samePc]

theorem one_observations_public (site : OneSite) (base : Val) (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 site.offset) (pcB : b.rip = base + BitVec.ofNat 64 site.offset)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) :
    parentTrace site.code a = parentTrace site.code b := by
  let a' := execute site.setup a
  let b' := execute site.setup b
  have setupA := setup_one site base a liveA pcA
  have setupB := setup_one site base b liveB pcB
  have frameA := one_setup_frame .rbp (.inl rfl) site base a liveA pcA
  have frameB := one_setup_frame .rbp (.inl rfl) site base b liveB pcB
  rw [OneSite.code, parent_trace_append,
    parent_trace_append,
    one_setup_observations site a b liveA liveB (pcA.trans pcB.symm)]
  congr 1
  apply copy_words_observations
  · exact setupA.live
  · exact setupB.live
  · rw [frameA.2.2, frameB.2.2, pcA, pcB]
  · exact setupA.source.trans setupB.source.symm
  · change Crypto.BlsFp12Conjugate.X86_64.dst a' = Crypto.BlsFp12Conjugate.X86_64.dst b'
    rw [setupA.dest, setupB.dest]
    cases site <;> simp [OneSite.destination, sameStack]

private theorem copy_words_accesses (indices : List Nat) (s : Cpu) (live : s.ms = none)
    {e : Crypto.X86_64.Event} {a : Crypto.ARM64.Imported.DataAccess}
    (seen : e ∈ parentTrace (indices.map copyOneWord).flatten s) (belongs : a ∈ e.2.2) :
    ∃ i ∈ indices, a = ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩ ∨
      a = ⟨true, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction indices generalizing s with
  | nil => simp [parentTrace] at seen
  | cons i rest ih =>
    simp only [List.map_cons, List.flatten_cons, parent_trace_append,
      List.mem_append] at seen
    rcases seen with first | later
    · rw [copy_word_observations s i live] at first
      simp only [List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl
      · obtain rfl := List.mem_singleton.mp belongs
        exact ⟨i, List.mem_cons_self, .inl rfl⟩
      · obtain rfl := List.mem_singleton.mp belongs
        exact ⟨i, List.mem_cons_self, .inr rfl⟩
    · let mid := execute (copyOneWord i) s
      have result := copy_one_effect s i live
      have ready : mid.ms = none := by change (execute (copyOneWord i) s).ms = none; rw [result]; exact live
      obtain ⟨j, found, hit⟩ := ih mid ready later
      have src : mid.regs.get .rcx = s.regs.get .rcx := by change (execute (copyOneWord i) s).regs.get _ = _; rw [result]; simp [Regs.get_set_ne]
      have dst : mid.regs.get .rdx = s.regs.get .rdx := by change (execute (copyOneWord i) s).regs.get _ = _; rw [result]; simp [Regs.get_set_ne]
      refine ⟨j, List.mem_cons_of_mem _ found, ?_⟩
      simpa only [src, dst] using hit

private theorem one_setup_empty (site : OneSite) (s : Cpu) (live : s.ms = none)
    {e : Crypto.X86_64.Event} (seen : e ∈ parentTrace site.setup s) : e.2.2 = [] := by
  cases site <;>
    simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset, parentTrace,
      Crypto.Poly1305.X86_64.leaWord, Crypto.ChaCha20.X86_64.fromReg,
      observes, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
      Ea.offset, BitVec.add_assoc] at seen ⊢
  all_goals rcases seen with rfl | rfl <;> rfl



theorem one_grants (site : OneSite) (base : Val) (rights : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (readable : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, (base + BitVec.ofNat 64 x86OneDelta.toNat) + BitVec.ofNat 64 (8 * i), 8⟩ p →
      X86.canonical p = true ∧ rights.readable p)
    (writable : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
      ⟨true, site.destination s + BitVec.ofNat 64 (8 * i), 8⟩ p →
      X86.canonical p = true ∧ rights.writable p) : DataGrants rights site.code s := by
  apply grants_from_events
  · intro e seen a belongs p hit
    rw [OneSite.code, parent_trace_append, List.mem_append] at seen
    rcases seen with setup | copies
    · rw [one_setup_empty site s live setup] at belongs
      cases belongs
    · let mid := execute site.setup s
      have ready := setup_one site base s live pc
      obtain ⟨i, fits, effect⟩ := copy_words_accesses (List.range 6) mid ready.live copies belongs
      have bound : i < 6 := List.mem_range.mp fits
      have source : mid.regs.get .rcx = base + BitVec.ofNat 64 x86OneDelta.toNat := ready.source
      have dest : mid.regs.get .rdx = site.destination s := ready.dest
      rcases effect with read | write
      · rw [read, source] at hit ⊢
        exact readable i bound p hit
      · rw [write, dest] at hit ⊢
        exact writable i bound p hit
  · cases site <;> (repeat' first | exact True.intro | refine And.intro (fun _ => ⟨_, rfl, rfl⟩) ?_)

private theorem zero_word_events (s : Cpu) (live : s.ms = none) :
    parentTrace zeroWord s = [(s.rip, saveWord .rcx 0 .rax 3, [⟨true, s.regs.get .rcx, 8⟩]),
      (s.rip + 3#64, ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩, [])] := by
  have store : X86.step (saveWord .rcx 0 .rax 3) s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax), rip := s.rip + 3#64} := by
    simpa [saveWord, Crypto.ChaCha20.X86_64.fromReg] using
      Crypto.HKDFSHA256.X86_64.store_reg s .rcx .rax 0#64 3 live
  simp only [zeroWord, parentTrace]
  rw [store]
  simp [saveWord, Crypto.ChaCha20.X86_64.fromReg,
    observes, swap, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

private theorem zero_events_public (n : Nat) (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (zeroA : a.regs.get .rax = 0#64) (zeroB : b.regs.get .rax = 0#64)
    (samePc : a.rip = b.rip) (sameDst : a.regs.get .rcx = b.regs.get .rcx) :
    parentTrace (List.replicate n zeroWord).flatten a = parentTrace (List.replicate n zeroWord).flatten b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, parent_trace_append]
    rw [zero_word_events a liveA, zero_word_events b liveB, samePc, sameDst]
    congr 1
    apply ih (execute zeroWord a) (execute zeroWord b)
    · rw [zero_word a liveA zeroA]; exact liveA
    · rw [zero_word b liveB zeroB]; exact liveB
    · rw [zero_word a liveA zeroA]; simpa [Regs.get_set_ne] using zeroA
    · rw [zero_word b liveB zeroB]; simpa [Regs.get_set_ne] using zeroB
    · rw [zero_word a liveA zeroA, zero_word b liveB zeroB]; simp [samePc]
    · rw [zero_word a liveA zeroA, zero_word b liveB zeroB]; simp [sameDst]



private theorem zero_start_public (site : ZeroSite) (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (samePc : a.rip = b.rip) : parentTrace (zeroStart site) a = parentTrace (zeroStart site) b := by
  simp (config := {decide := true}) [zeroStart, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, liveA, liveB,
    Cpu.setReg, Cpu.setRip, Ea.offset, samePc]

theorem zero_observations_public (site : ZeroSite) (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (samePc : a.rip = b.rip) (sameStack : a.regs.get .rsp = b.regs.get .rsp) :
    parentTrace (zeroCode site) a = parentTrace (zeroCode site) b := by
  let a' := execute (zeroStart site) a
  let b' := execute (zeroStart site) b
  have readyA := zero_start site a liveA
  have readyB := zero_start site b liveB
  rw [zeroCode, parent_trace_append, parent_trace_append, zero_start_public site a b liveA liveB samePc]
  congr 1
  apply zero_events_public
  · exact readyA.2.2.2.1
  · exact readyB.2.2.2.1
  · exact readyA.2.1
  · exact readyB.2.1
  · rw [readyA.2.2.2.2, readyB.2.2.2.2, samePc]
  · rw [readyA.1, readyB.1, sameStack]

private theorem zero_word_accesses (n : Nat) (s : Cpu) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) {e : Crypto.X86_64.Event} {a : Crypto.ARM64.Imported.DataAccess}
    (seen : e ∈ parentTrace (List.replicate n zeroWord).flatten s) (belongs : a ∈ e.2.2) :
    ∃ i < n, a = ⟨true, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction n generalizing s with
  | zero => simp [parentTrace] at seen
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, parent_trace_append, List.mem_append] at seen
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
    (seen : e ∈ parentTrace (zeroStart site) s) : e.2.2 = [] := by
  simp (config := {decide := true}) [zeroStart, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, live,
    Cpu.setReg, Cpu.setRip, Ea.offset] at seen ⊢
  rcases seen with rfl | rfl <;> rfl

theorem zero_grants (site : ZeroSite) (rights : Authority) (s : Cpu) (live : s.ms = none)
    (writable : ∀ i < site.words, ∀ p, Crypto.X86_64.DataByte
      ⟨true, site.dest (s.regs.get .rsp) + BitVec.ofNat 64 (8 * i), 8⟩ p →
      X86.canonical p = true ∧ rights.writable p) : DataGrants rights (zeroCode site) s := by
  apply grants_from_events
  · intro e seen a belongs p hit
    rw [zeroCode, parent_trace_append, List.mem_append] at seen
    rcases seen with setup | writes
    · rw [zero_setup_empty site s live setup] at belongs
      cases belongs
    · let mid := execute (zeroStart site) s
      have ready := zero_start site s live
      obtain ⟨i, fits, relation⟩ := zero_word_accesses site.words mid ready.2.2.2.1 ready.2.1 writes belongs
      rw [relation, ready.1] at hit ⊢
      exact writable i fits p hit
  · cases site <;> (repeat' first | exact True.intro | refine And.intro (fun _ => ⟨_, rfl, rfl⟩) ?_)

#print axioms events_length
#print axioms one_observations_public
#print axioms one_grants
#print axioms zero_observations_public
#print axioms zero_grants

end Crypto.BlsAggregate.X86_64
