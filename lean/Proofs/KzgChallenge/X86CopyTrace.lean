import Proofs.KzgChallenge.X86Fetched
import Proofs.HMACSHA256.X86RepeatTrace

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copySteps_prefix copyData copyEvents localAccesses)

theorem copy_site (image : Image) (site : CopySite) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks image) site.offset = some copyByte := by
  cases image <;> cases site <;> decide +kernel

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

theorem copy_fetched {image : Image} {base : Val} {authority : Authority} (s : Cpu) (site : CopySite)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (text : CodeAuthority (chunks image) base authority) (code : loaded (chunks image) base s)
    (fetch : ∀ p, DataByte ⟨false, s.rip, 2⟩ p → canonical p = true ∧ authority.executable p)
    (live : s.ms = none) (direction : s.flags.df = false)
    (length : s.regs.get .rcx = BitVec.ofNat 64 site.count)
    (separated : ∀ j < site.count, site.count ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - s.regs.get .rdi).toNat)
    (read : ∀ j < site.count, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < site.count, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 j)) :
    LinkedReplay (family image base) authority s (copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) site.count)
      (copySteps s (site.count + 1)) := by
  have small : site.offset < 2 ^ 64 := by cases site <;> decide +kernel
  have bound : site.count < 2 ^ 64 := by cases site <;> decide +kernel
  let data := copyData (s.regs.get .rsi) (s.regs.get .rdi) site.count
  suffices ∀ n ≤ site.count + 1, LinkedReplay (family image base) authority s
      ((List.range n).map (fun j => (s.rip, copyByte, data j))) (copySteps s n) from this _ (Nat.le_refl _)
  intro n bounded
  induction n with
  | zero => exact .nil _
  | succ j ih =>
    have current : j ≤ site.count := by omega
    have earlier := ih (by omega)
    have p := copySteps_prefix s site.count j live direction length bound separated current
    let t := copySteps s j
    have source : t.regs.get .rsi = _ := p.source
    have dest : t.regs.get .rdi = _ := p.dest
    have observed : localAccesses t copyByte = some (data j) := by
      have empty := remaining_zero p.remaining bound current
      by_cases active : j < site.count
      · have nz : t.regs.get .rcx ≠ 0#64 := fun h => empty.mp h active
        simp only [localAccesses, copyByte, data, copyData, if_neg nz, if_pos active, source, dest]
      · have eq : t.regs.get .rcx = 0#64 := empty.mpr active
        simp only [localAccesses, copyByte, data, copyData, if_pos eq, if_neg active]
    have rights : Crypto.HMACSHA256.X86_64.PermittedAccesses authority t copyByte (data j) := by
      refine ⟨?_, ?_⟩
      · rw [show t.rip = s.rip from p.rip]
        exact fetch
      · intro a seen addr hit
        by_cases active : j < site.count
        · simp only [data, copyData, if_pos active, List.mem_cons, List.not_mem_nil, or_false] at seen
          rcases seen with h | h <;> subst a
          · rw [single_byte hit]; exact read j active
          · rw [single_byte hit]; exact write j active
        · simp [data, copyData, active] at seen
    have one := fetched_step (copy_site image site) (p.rip.trans pc) small (earlier.keeps_code text code)
      p.live .copy observed rights
    rw [show t.rip = s.rip from p.rip] at one
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact earlier.append one

end Crypto.Kzg.Challenge.X86_64
