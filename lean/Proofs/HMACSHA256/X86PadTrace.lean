import Proofs.HMACSHA256.X86Ranges
import Proofs.HMACSHA256.X86Pad

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false

def PadSite.wordEvents (site : PadSite) (pc src dst : Val) (n : Nat) : List Event :=
  let len := site.loadBytes n
  let srcDisp := BitVec.ofNat 64 (8 * n)
  let dstDisp := BitVec.ofNat 64 (site.offset + 8 * n)
  List.zipWith (fun (ip, data) instruction => (ip, instruction, data))
    [(pc, [⟨false, src + srcDisp, 8⟩]), (pc + BitVec.ofNat 64 len, []),
     (pc + BitVec.ofNat 64 len + 3#64, [⟨true, dst + dstDisp, 8⟩])]
    (site.word n)

def PadSite.events (site : PadSite) (pc src dst : Val) : Nat → List Event
  | 0 => []
  | n + 1 => site.events pc src dst n ++
      site.wordEvents (pc + BitVec.ofNat 64 (site.bytes n)) src dst n

private theorem pad_word_facts (site : PadSite) (n : Nat) (s : Cpu)
    (live : s.ms = none) (direction : s.flags.df = false) :
    ((rangeStates (site.word n) s).map Cpu.rip = rangeAddresses s.rip (site.word n)) ∧
    (∀ t ∈ rangeStates (site.word n) s, t.ms = none ∧ t.flags.df = false) ∧
    rangeEvents (site.word n) s =
      site.wordEvents s.rip (s.regs.get (site.source)) (s.regs.get (site.dest)) n := by
  cases site <;>
    simp (config := {decide := true}) [PadSite.word, PadSite.wordEvents, rangeStates, rangeEvents, rangeAddresses,
      localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, load_word, xor_word,
      Cpu.undefBit, Regs.get_set_ne, Flags.logic, Flags.fromResult, live, direction,
      PadSite.loadBytes, PadSite.source, PadSite.dest, PadSite.offset, Size.bytes, show (0 : Val) = 0#64 from rfl]

private theorem pad_code_bytes (site : PadSite) (n : Nat) :
    ((site.code n).map Instr.len).sum = site.bytes n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PadSite.code, PadSite.bytes, List.map_append, List.sum_append, ih, PadSite.groupBytes]
    unfold PadSite.word
    simp [Nat.add_assoc]

theorem pad_site_facts (site : PadSite) (n : Nat) (s : Cpu)
    (live : s.ms = none) (direction : s.flags.df = false) (count : n ≤ 8)
    (apart : ∀ i : Fin 64, 64 ≤
      (s.regs.get (site.source) + BitVec.ofNat 64 i.val - site.destination s).toNat) :
    ((rangeStates (site.code n) s).map Cpu.rip = rangeAddresses s.rip (site.code n)) ∧
    (∀ t ∈ rangeStates (site.code n) s, t.ms = none ∧ t.flags.df = false) ∧
    rangeEvents (site.code n) s =
      site.events s.rip (s.regs.get (site.source)) (s.regs.get (site.dest)) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [PadSite.code, rangeStates], rfl⟩
  | succ n ih =>
    let mid := X86.run (site.code n) s
    obtain ⟨frontPC, frontLive, frontEvents⟩ := ih (by omega)
    have prev := pad_site_prefix s site n live (by omega) apart
    obtain ⟨backPC, backLive, backEvents⟩ :=
      pad_word_facts site n mid prev.live (prev.direction.trans direction)
    have src : mid.regs.get (site.source) = s.regs.get (site.source) :=
      prev.regs _ (by cases site <;> decide)
    have dst : mid.regs.get (site.dest) = s.regs.get (site.dest) :=
      prev.regs _ (by cases site <;> decide)
    refine ⟨?_, ?_, ?_⟩
    · rw [PadSite.code, rangeStates_append, rangeAddresses_append, List.map_append, frontPC,
        backPC, pad_code_bytes, prev.pc]
    · intro t seen
      rw [PadSite.code, rangeStates_append] at seen
      rcases List.mem_append.mp seen with before | after
      · exact frontLive t before
      · exact backLive t after
    · rw [PadSite.code, rangeEvents_append, frontEvents, backEvents, prev.pc, src, dst]
      rfl

private theorem pad_word_known (site : PadSite) (n : Nat) :
    ∀ i ∈ site.word n, LocalInstruction i ∧ 0 < i.len := by
  intro i seen
  unfold PadSite.word at seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · refine ⟨.scalar ⟨.mov _ _ _, rfl⟩, ?_⟩
    change 0 < site.loadBytes n
    cases site <;> simp [PadSite.loadBytes]
  · exact ⟨.scalar ⟨.bin _ _ _ _, rfl⟩, by change 0 < 3; decide⟩
  · exact ⟨.scalar ⟨.mov _ _ _, rfl⟩, by
    change 0 < site.storeBytes n
    cases site <;> simp [PadSite.storeBytes] <;> split <;> decide⟩

private theorem pad_code_known (site : PadSite) (n : Nat) :
    ∀ i ∈ site.code n, LocalInstruction i ∧ 0 < i.len := by
  induction n with
  | zero => simp [PadSite.code]
  | succ n ih =>
    intro i seen
    rcases List.mem_append.mp seen with good | good
    · exact ih i good
    · exact pad_word_known site n i good

private theorem pad_rights (site : PadSite) (n : Nat) (pc src dst : Val) (authority : Authority)
    (read : ∀ j < 8 * n, canonical (src + BitVec.ofNat 64 j) = true ∧ authority.readable (src + BitVec.ofNat 64 j))
    (write : ∀ j < 8 * n, canonical (dst + BitVec.ofNat 64 (site.offset + j)) = true ∧
      authority.writable (dst + BitVec.ofNat 64 (site.offset + j))) :
    ∀ e ∈ site.events pc src dst n, ∀ a ∈ e.2.2, ∀ p, DataByte a p →
      canonical p = true ∧ if a.write then authority.writable p else authority.readable p := by
  induction n with
  | zero => simp [PadSite.events]
  | succ n ih =>
    intro e event a observed p hit
    rcases List.mem_append.mp event with more | last
    · exact ih (fun j h => read j (by omega)) (fun j h => write j (by omega)) e more a observed p hit
    · simp only [PadSite.wordEvents, PadSite.word, List.zipWith, List.mem_cons,
        List.not_mem_nil, or_false] at last
      rcases last with h | h | h <;> rw [h] at observed
      · obtain rfl : a = ⟨false, src + BitVec.ofNat 64 (8 * n), 8⟩ := List.mem_singleton.mp observed
        obtain ⟨k, hk, rfl⟩ := hit
        change k < 8 at hk
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact read _ (by omega)
      · exact False.elim (List.not_mem_nil observed)
      · obtain rfl : a = ⟨true, dst + BitVec.ofNat 64 (site.offset + 8 * n), 8⟩ :=
          List.mem_singleton.mp observed
        obtain ⟨k, hk, rfl⟩ := hit
        change k < 8 at hk
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
        exact write _ (by omega)

abbrev padWordEvents (outer : Bool) (pc src dst : Val) (n : Nat) : List Event :=
  (PadSite.hmac outer).wordEvents pc src dst n

abbrev x86PadEvents (outer : Bool) (pc src dst : Val) (n : Nat) : List Event :=
  (PadSite.hmac outer).events pc src dst n

theorem pad_code_facts (outer : Bool) (n : Nat) (s : Cpu)
    (live : s.ms = none) (direction : s.flags.df = false) (count : n ≤ 8)
    (apart : ∀ i : Fin 64, 64 ≤
      (s.regs.get (sourceReg outer) + BitVec.ofNat 64 i.val - padDestination s outer).toNat) :
    ((rangeStates (padCode outer n) s).map Cpu.rip = rangeAddresses s.rip (padCode outer n)) ∧
    (∀ t ∈ rangeStates (padCode outer n) s, t.ms = none ∧ t.flags.df = false) ∧
    rangeEvents (padCode outer n) s =
      x86PadEvents outer s.rip (s.regs.get (sourceReg outer)) (s.regs.get (destReg outer)) n :=
  pad_site_facts (PadSite.hmac outer) n s live direction count apart

theorem pad_site_ready (site : PadSite) (r : Routine) (off : Nat) (base : Val) (s : Cpu) (authority : Authority)
    (decoded : decodeRange r off 24 = some (site.code 8))
    (addressable : r.image.size < 2 ^ 64)
    (bounded : off + ((site.code 8).map Instr.len).sum ≤ r.image.size)
    (live : s.ms = none) (direction : s.flags.df = false)
    (apart : ∀ i : Fin 64, 64 ≤
      (s.regs.get site.source + BitVec.ofNat 64 i.val - site.destination s).toNat)
    (pc : s.rip = routineAddress base r + BitVec.ofNat 64 off)
    (text : ∀ j < r.image.size,
      canonical (routineAddress base r + BitVec.ofNat 64 j) = true ∧
      authority.executable (routineAddress base r + BitVec.ofNat 64 j))
    (read : ∀ j < 64, canonical (s.regs.get site.source + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get site.source + BitVec.ofNat 64 j))
    (write : ∀ j < 64, canonical (site.destination s + BitVec.ofNat 64 j) = true ∧
      authority.writable (site.destination s + BitVec.ofNat 64 j)) :
    RangeReady r base authority off s (site.code 8) := by
  obtain ⟨pcs, productive, obs⟩ := pad_site_facts site 8 s live direction (by decide) apart
  refine range_ready_of_events decoded addressable bounded (pad_code_known site 8) text (pc ▸ pcs) productive ?_
  rw [obs]
  apply pad_rights _ _ _ _ _ _ read
  intro j hj
  simpa only [PadSite.destination, BitVec.ofNat_add, BitVec.add_assoc] using write j hj

theorem pad_range_ready (outer : Bool) (base : Val) (s : Cpu) (authority : Authority)
    (live : s.ms = none) (direction : s.flags.df = false)
    (apart : ∀ i : Fin 64, 64 ≤
      (s.regs.get (sourceReg outer) + BitVec.ofNat 64 i.val - padDestination s outer).toNat)
    (pc : s.rip = routineAddress base (if outer then finish else entry) +
      BitVec.ofNat 64 (if outer then 0x45 else 0x72))
    (text : ∀ j < (if outer then finish else entry).image.size,
      canonical (routineAddress base (if outer then finish else entry) + BitVec.ofNat 64 j) = true ∧
      authority.executable (routineAddress base (if outer then finish else entry) + BitVec.ofNat 64 j))
    (read : ∀ j < 64, canonical (s.regs.get (sourceReg outer) + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get (sourceReg outer) + BitVec.ofNat 64 j))
    (write : ∀ j < 64, canonical (padDestination s outer + BitVec.ofNat 64 j) = true ∧
      authority.writable (padDestination s outer + BitVec.ofNat 64 j)) :
    RangeReady (if outer then finish else entry) base authority (if outer then 0x45 else 0x72) s (padCode outer 8) := by
  exact pad_site_ready (PadSite.hmac outer) _ _ base s authority
    (by cases outer; exact entry_pad_decoded; exact finish_pad_decoded)
    (by cases outer <;> decide +kernel) (by cases outer <;> decide +kernel)
    live direction apart pc text read write

end Crypto.HMACSHA256.X86_64
