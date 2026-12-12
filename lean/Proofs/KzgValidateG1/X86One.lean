import Proofs.KzgValidateG1.X86Replay

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.KzgValidateG1.Image (x86OneDelta)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants grants_from_events)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect execute_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord copy_six_prefix copy_one_effect)

inductive OneSite where
  | infinityX | infinityY

def OneSite.offset : OneSite → Nat
  | .infinityX => 75
  | .infinityY => 132

def OneSite.destination : OneSite → Cpu → Val
  | .infinityX => fun s => s.regs.get .rbp
  | .infinityY => fun s => s.regs.get .rbp + 48#64

def OneSite.target : OneSite → Instr
  | .infinityX => leaWord .rdx .rbp 0 4
  | .infinityY => leaWord .rdx .rbp 48 4

def OneSite.setup (site : OneSite) : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofInt 64 (x86OneDelta - site.offset - 7)}, 7⟩,
    site.target]
def OneSite.code (site : OneSite) : List Instr := site.setup ++ ((List.range 6).map copyOneWord).flatten

theorem one_checked (adx : Bool) (site : OneSite) :
    checkFragmentIn (bytes adx) site.offset site.code = true := by
  cases adx <;> cases site <;> decide +kernel

structure OneReady (site : OneSite) (base : Val) (s t : Cpu) : Prop where
  source : src t = base + BitVec.ofInt 64 x86OneDelta
  dest : dst t = site.destination s
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem setup_one (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) : OneReady site base s (execute site.setup s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset, OneSite.destination,
      execute, leaWord, Crypto.ChaCha20.X86_64.fromReg, src, dst, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
      Cpu.getReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, pc, x86OneDelta]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem store_one (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6)) :
    byteView (execute site.code s).mem =
      copyWords (byteView s.mem) (site.destination s) (base + BitVec.ofInt 64 x86OneDelta) 6 := by
  let mid := execute site.setup s
  have ready := setup_one site base s live pc
  have dest : dst mid = site.destination s := ready.dest
  have source : src mid = base + BitVec.ofInt 64 x86OneDelta := ready.source
  have facts := copy_six_prefix mid ready.live (by rw [dest]; exact destValid)
    (by rw [source]; exact sourceValid) (by rw [dest, source]; exact separate) 6 (by decide)
  rw [OneSite.code, execute_append]
  change byteView (execute ((List.range 6).map copyOneWord).flatten mid).mem = _
  rw [facts.1, source, dest, ready.memory]

theorem stored_one_bytes (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6)) :
    (Crypto.BlsFpNeg.ARM64.readWords (byteView (execute site.code s).mem) (site.destination s)).bytes =
      (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (base + BitVec.ofInt 64 x86OneDelta)).bytes := by
  rw [store_one site base s live pc sourceValid destValid separate]
  exact congrArg Crypto.BlsFpNeg.Words.bytes (Crypto.BlsG1Uncompress.ARM64.copied_field _ _ _)

theorem stored_one_outside (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6))
    (p : Val) (outside : ¬(copiedRegion (site.destination s) 6).Contains p) :
    (byteView (execute site.code s).mem).cells p = (byteView s.mem).cells p := by
  rw [store_one site base s live pc sourceValid destValid separate]
  exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ destValid p outside


set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem one_setup_frame (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    let out := execute site.setup s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      out.rip = s.rip + BitVec.ofNat 64 (7 + site.target.len) := by
  cases site <;> simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset,
    execute, Crypto.Poly1305.X86_64.leaWord, Crypto.ChaCha20.X86_64.fromReg, step, Cpu.stopped,
    live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, pc, x86OneDelta]

private theorem copy_words_frame (n : Nat) (s : Cpu) (live : s.ms = none) :
    let out := execute ((List.range n).map copyOneWord).flatten s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 (if n = 0 then 0 else 8 * n - 2) := by
  induction n with
  | zero => simp [execute, live]
  | succ n ih =>
    let mid := execute ((List.range n).map copyOneWord).flatten s
    obtain ⟨sp, bp, running, pc⟩ := ih
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change (execute (copyOneWord n) mid).regs.get .rsp = _ ∧
      (execute (copyOneWord n) mid).regs.get .rbp = _ ∧ (execute (copyOneWord n) mid).ms = _ ∧
      (execute (copyOneWord n) mid).rip = _
    rw [copy_one_effect mid n running]
    refine ⟨?_, ?_, running, ?_⟩
    · simpa [Regs.get_set_ne] using sp
    · simpa [Regs.get_set_ne] using bp
    · change mid.rip + BitVec.ofNat 64 (2 * (if n = 0 then 3 else 4)) = _
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
      by_cases h : n = 0 <;> simp [h] <;> congr 1 <;> omega

theorem one_replay_frame (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    let out := execute site.code s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 (7 + site.target.len + 46) := by
  let mid := execute site.setup s
  have ready := setup_one site base s live pc
  have start := one_setup_frame site base s live pc
  have finish := copy_words_frame 6 mid ready.live
  rw [OneSite.code, execute_append]
  exact ⟨finish.1.trans start.1, finish.2.1.trans start.2.1, finish.2.2.1, by
    rw [finish.2.2.2, start.2.2, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl⟩

theorem one_linked {adx : Bool} {base : Val} {rights : Authority} (site : OneSite) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (image : loaded (bytes adx) base s)
    (entry : CodeAuthority (bytes adx) base rights) (live : s.ms = none)
    (grants : DataGrants rights site.code s) :
    ∃ events, LinkedReplay (family adx base) rights s events (execute site.code s) ∧
      events = observations site.code s ∧ loaded (bytes adx) base (execute site.code s) := by
  have result := one_replay_frame site base s live pc
  obtain ⟨events, run⟩ := wrapper_replay (one_checked adx site) pc image entry grants result.2.2.1
  have linked := wrapper_link run
  exact ⟨events, linked, replay_observes run, linked.keeps_code ⟨entry.code, entry.separate⟩ image⟩

private theorem copy_word_observations (s : Cpu) (i : Nat) (live : s.ms = none) :
    let off := BitVec.ofNat 64 (8 * i)
    let width := if i = 0 then 3 else 4
    observations (copyOneWord i) s =
      [(s.rip, Crypto.Poly1305.X86_64.loadWord .rax .rcx off width,
        [⟨false, s.regs.get .rcx + off, 8⟩]),
       (s.rip + BitVec.ofNat 64 width, Crypto.Poly1305.X86_64.saveWord .rdx off .rax width,
        [⟨true, s.regs.get .rdx + off, 8⟩])] := by
  simp only [copyOneWord, observations]
  rw [Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ live]
  simp [Crypto.Poly1305.X86_64.loadWord, Crypto.Poly1305.X86_64.saveWord,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset,
    Regs.get_set_ne, BitVec.add_comm]

private theorem copy_words_observations (indices : List Nat) (a b : Cpu)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (samePc : a.rip = b.rip)
    (sameSrc : a.regs.get .rcx = b.regs.get .rcx) (sameDst : a.regs.get .rdx = b.regs.get .rdx) :
    observations (indices.map copyOneWord).flatten a = observations (indices.map copyOneWord).flatten b := by
  induction indices generalizing a b with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.flatten_cons, Crypto.BlsG1Neg.X86_64.observations_append]
    rw [copy_word_observations a i aliveA, copy_word_observations b i aliveB, samePc, sameSrc, sameDst]
    congr 1
    apply ih (execute (copyOneWord i) a) (execute (copyOneWord i) b)
    · rw [copy_one_effect a i aliveA]; exact aliveA
    · rw [copy_one_effect b i aliveB]; exact aliveB
    · rw [copy_one_effect a i aliveA, copy_one_effect b i aliveB]; simp only [samePc]
    · rw [copy_one_effect a i aliveA, copy_one_effect b i aliveB]; simp [Regs.get_set_ne, sameSrc]
    · rw [copy_one_effect a i aliveA, copy_one_effect b i aliveB]; simp [Regs.get_set_ne, sameDst]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem one_setup_observations (site : OneSite) (a b : Cpu) (liveA : a.ms = none)
    (liveB : b.ms = none) (samePc : a.rip = b.rip) :
    observations site.setup a = observations site.setup b := by
  cases site <;> simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset,
    observations, Crypto.Poly1305.X86_64.leaWord, Crypto.ChaCha20.X86_64.fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, liveA, liveB, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc, samePc]

theorem one_observations_public (site : OneSite) (base : Val) (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 site.offset) (pcB : b.rip = base + BitVec.ofNat 64 site.offset)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp) :
    observations site.code a = observations site.code b := by
  let a' := execute site.setup a
  let b' := execute site.setup b
  have setupA := setup_one site base a liveA pcA
  have setupB := setup_one site base b liveB pcB
  have frameA := one_setup_frame site base a liveA pcA
  have frameB := one_setup_frame site base b liveB pcB
  rw [OneSite.code, Crypto.BlsG1Neg.X86_64.observations_append,
    Crypto.BlsG1Neg.X86_64.observations_append,
    one_setup_observations site a b liveA liveB (pcA.trans pcB.symm)]
  congr 1
  apply copy_words_observations
  · exact setupA.live
  · exact setupB.live
  · rw [frameA.2.2, frameB.2.2, pcA, pcB]
  · exact setupA.source.trans setupB.source.symm
  · change Crypto.BlsFp12Conjugate.X86_64.dst a' = Crypto.BlsFp12Conjugate.X86_64.dst b'
    rw [setupA.dest, setupB.dest]
    cases site <;> simp [OneSite.destination, sameStack, sameOutput]

theorem paired_one_linked {adx : Bool} {base : Val} {rightsA rightsB : Authority} (site : OneSite) (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 site.offset) (pcB : b.rip = base + BitVec.ofNat 64 site.offset)
    (imageA : loaded (bytes adx) base a) (imageB : loaded (bytes adx) base b)
    (entryA : CodeAuthority (bytes adx) base rightsA) (entryB : CodeAuthority (bytes adx) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (grantsA : DataGrants rightsA site.code a) (grantsB : DataGrants rightsB site.code b) :
    ∃ events, LinkedReplay (family adx base) rightsA a events (execute site.code a) ∧
      LinkedReplay (family adx base) rightsB b events (execute site.code b) ∧
      loaded (bytes adx) base (execute site.code a) ∧ loaded (bytes adx) base (execute site.code b) := by
  obtain ⟨ea, pathA, seenA, loadedA⟩ := one_linked site a pcA imageA entryA liveA grantsA
  obtain ⟨eb, pathB, seenB, loadedB⟩ := one_linked site b pcB imageB entryB liveB grantsB
  have same : ea = eb := by rw [seenA, seenB, one_observations_public site base a b pcA pcB liveA liveB sameStack sameOutput]
  exact ⟨ea, pathA, same ▸ pathB, loadedA, loadedB⟩

private theorem copy_words_accesses (indices : List Nat) (s : Cpu) (live : s.ms = none)
    {e : Crypto.X86_64.Event} {a : Crypto.ARM64.Imported.DataAccess}
    (seen : e ∈ observations (indices.map copyOneWord).flatten s) (belongs : a ∈ e.2.2) :
    ∃ i ∈ indices, a = ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩ ∨
      a = ⟨true, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction indices generalizing s with
  | nil => simp [observations] at seen
  | cons i rest ih =>
    simp only [List.map_cons, List.flatten_cons, Crypto.BlsG1Neg.X86_64.observations_append,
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
    {e : Crypto.X86_64.Event} (seen : e ∈ observations site.setup s) : e.2.2 = [] := by
  cases site <;>
    simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset, observations,
      Crypto.Poly1305.X86_64.leaWord, Crypto.ChaCha20.X86_64.fromReg,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc] at seen ⊢
  all_goals rcases seen with rfl | rfl <;> rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem one_grants (adx : Bool) (site : OneSite) (base : Val) (rights : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (readable : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, (base + BitVec.ofInt 64 x86OneDelta) + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rights.readable p)
    (writable : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
      ⟨true, site.destination s + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rights.writable p) : DataGrants rights site.code s := by
  apply grants_from_events
  · intro e seen a belongs p hit
    rw [OneSite.code, Crypto.BlsG1Neg.X86_64.observations_append, List.mem_append] at seen
    rcases seen with setup | copies
    · rw [one_setup_empty site s live setup] at belongs
      cases belongs
    · let mid := execute site.setup s
      have ready := setup_one site base s live pc
      obtain ⟨i, fits, effect⟩ := copy_words_accesses (List.range 6) mid ready.live copies belongs
      have bound : i < 6 := List.mem_range.mp fits
      have source : mid.regs.get .rcx = base + BitVec.ofInt 64 x86OneDelta := ready.source
      have dest : mid.regs.get .rdx = site.destination s := ready.dest
      rcases effect with read | write
      · rw [read, source] at hit ⊢
        exact readable i bound p hit
      · rw [write, dest] at hit ⊢
        exact writable i bound p hit
  · exact checked_supported (one_checked adx site)

end Crypto.KzgValidateG1.X86_64
