import Proofs.BlsXmd.X86Fetched
import Proofs.HMACSHA256.X86RepeatTrace
import Proofs.HMACSHA256.X86FetchedCopy

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256.X86_64 (copySteps copySteps_prefix copyData copyEvents copy_done copyByte_empty)

structure CopyResult (count : Nat) (s out : Cpu) : Prop where
  next : out.rip = s.rip + 2#64
  live : out.ms = none
  flags : out.flags = s.flags
  source : out.regs.get .rsi = s.regs.get .rsi + BitVec.ofNat 64 count
  destination : out.regs.get .rdi = s.regs.get .rdi + BitVec.ofNat 64 count
  length : out.regs.get .rcx = 0#64
  other : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → out.regs.get r = s.regs.get r
  bytes : ∀ i < count, out.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i) =
    s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i)
  frame : ∀ p, count ≤ (p - s.regs.get .rdi).toNat → out.mem.read p = s.mem.read p

theorem copy_result (count : Nat) (s : Cpu) (live : s.ms = none)
    (bound : count < 2 ^ 64) (direction : s.flags.df = false) (length : s.regs.get .rcx = BitVec.ofNat 64 count)
    (separated : ∀ i < count,
      count ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rdi).toNat) :
    CopyResult count s (copySteps s (count + 1)) := by
  have pref := copySteps_prefix s count count live direction length bound separated (Nat.le_refl _)
  have counter : (copySteps s count).regs.get .rcx = 0#64 := by
    rw [pref.remaining, Nat.sub_self]
  have done := copy_done s count live direction length bound separated
  refine ⟨done.1, done.2.1, done.2.2.1, ?_, ?_, ?_, ?_, done.2.2.2.1, done.2.2.2.2⟩
  all_goals
    dsimp only [copySteps]
    rw [copyByte_empty _ pref.live counter]
  · exact pref.source
  · exact pref.dest
  · exact counter
  · exact pref.otherRegs

private theorem remaining_zero {v : Val} {count j : Nat}
    (remaining : v = BitVec.ofNat 64 (count - j)) (bound : count < 2 ^ 64) (jBound : j ≤ count) :
    v = 0#64 ↔ ¬ j < count := by
  rw [remaining]
  constructor
  · intro eq
    have num := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : count - j < 2 ^ 64)] at num
    change count - j = 0 at num
    omega
  · intro done
    rw [show count - j = 0 by omega]

private theorem single_byte {write : Bool} {addr p : Val} (seen : DataByte ⟨write, addr, 1⟩ p) :
    p = addr := by
  obtain ⟨i, hi, rfl⟩ := seen
  change i < 1 at hi
  have : i = 0 := by omega
  subst i
  simp

theorem copy_fetched {image : Image} {base : Val} {authority : Authority} (s : Cpu) {off count : Nat}
    (parsed : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) off = some copyByte)
    (small : off < 2 ^ 64) (bound : count < 2 ^ 64)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority (chunks (.worker image)) base authority) (code : loaded (chunks (.worker image)) base s)
    (fetch : ∀ p, DataByte ⟨false, s.rip, 2⟩ p → canonical p = true ∧ authority.executable p)
    (live : s.ms = none) (direction : s.flags.df = false)
    (length : s.regs.get .rcx = BitVec.ofNat 64 count)
    (separated : ∀ j < count, count ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - s.regs.get .rdi).toNat)
    (read : ∀ j < count, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < count, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 j)) :
    LinkedReplay (family (.worker image) base) authority s (copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) count)
      (copySteps s (count + 1)) := by
  let data := copyData (s.regs.get .rsi) (s.regs.get .rdi) count
  suffices ∀ n ≤ count + 1, LinkedReplay (family (.worker image) base) authority s
      ((List.range n).map (fun j => (s.rip, copyByte, data j))) (copySteps s n) from this _ (Nat.le_refl _)
  intro n bounded
  induction n with
  | zero => exact .nil _
  | succ j ih =>
    have current : j ≤ count := by omega
    have earlier := ih (by omega)
    have p := copySteps_prefix s count j live direction length bound separated current
    let t := copySteps s j
    have source : t.regs.get .rsi = _ := p.source
    have dest : t.regs.get .rdi = _ := p.dest
    have observed : localAccesses t copyByte = some (data j) := by
      have empty := remaining_zero p.remaining bound current
      by_cases active : j < count
      · have nz : t.regs.get .rcx ≠ 0#64 := fun h => empty.mp h active
        simp only [localAccesses, copyByte, data, copyData, if_neg nz, if_pos active, source, dest]
      · have eq : t.regs.get .rcx = 0#64 := empty.mpr active
        simp only [localAccesses, copyByte, data, copyData, if_pos eq, if_neg active]
    have rights : Crypto.HMACSHA256.X86_64.PermittedAccesses authority t copyByte (data j) := by
      refine ⟨?_, ?_⟩
      · rw [show t.rip = s.rip from p.rip]
        exact fetch
      · intro a seen addr hit
        by_cases active : j < count
        · simp only [data, copyData, if_pos active, List.mem_cons, List.not_mem_nil, or_false] at seen
          rcases seen with h | h <;> subst a
          · rw [single_byte hit]; exact read j active
          · rw [single_byte hit]; exact write j active
        · simp [data, copyData, active] at seen
    have one := fetched_step parsed (p.rip.trans pc) small (earlier.keeps_code text code)
      p.live .copy observed rights
    rw [show t.rip = s.rip from p.rip] at one
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact earlier.append one

#print axioms copy_result
#print axioms copy_fetched

end Crypto.BlsXmd.X86_64
