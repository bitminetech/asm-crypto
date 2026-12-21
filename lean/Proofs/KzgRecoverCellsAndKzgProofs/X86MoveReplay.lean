import Proofs.KzgRecoverCellsAndKzgProofs.X86ZeroDone
import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeCall
import Proofs.KzgCellChallenge.X86CopyTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Move
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copySteps_prefix copyData copyEvents localAccesses)

open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.X86_64 (byteView)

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

theorem copy_fetched {width : Nat} (bound : width < 2 ^ 64) {image : List (Array UInt8)} {base : Val} {authority : Authority} (s : Cpu) {off : Nat}
    (site : Crypto.X86_64.FieldReplay.decodeAt decodeChunk image off = some copyByte)
    (small : off < 2^64)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority image base authority) (code : loaded image base s)
    (fetch : ∀ p, DataByte ⟨false, s.rip, 2⟩ p → canonical p = true ∧ authority.executable p)
    (live : s.ms = none) (direction : s.flags.df = false)
    (length : s.regs.get .rcx = BitVec.ofNat 64 width)
    (separated : ∀ j < width, width ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - s.regs.get .rdi).toNat)
    (read : ∀ j < width, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < width, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 j)) :
    LinkedReplay (PointArgs.family image base) authority s (copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) width)
      (copySteps s (width + 1)) := by
  let data := copyData (s.regs.get .rsi) (s.regs.get .rdi) width
  suffices ∀ n ≤ width + 1, LinkedReplay (PointArgs.family image base) authority s
      ((List.range n).map (fun j => (s.rip, copyByte, data j))) (copySteps s n) from this _ (Nat.le_refl _)
  intro n bounded
  induction n with
  | zero => exact .nil _
  | succ j ih =>
    have current : j ≤ width := by omega
    have earlier := ih (by omega)
    have p := copySteps_prefix s width j live direction length bound separated current
    let t := copySteps s j
    have source : t.regs.get .rsi = _ := p.source
    have dest : t.regs.get .rdi = _ := p.dest
    have observed : localAccesses t copyByte = some (data j) := by
      have empty := remaining_zero p.remaining bound current
      by_cases active : j < width
      · have nz : t.regs.get .rcx ≠ 0#64 := fun h => empty.mp h active
        simp only [localAccesses, copyByte, data, copyData, if_neg nz, if_pos active, source, dest]
      · have eq : t.regs.get .rcx = 0#64 := empty.mpr active
        simp only [localAccesses, copyByte, data, copyData, if_pos eq, if_neg active]
    have rights : Crypto.HMACSHA256.X86_64.PermittedAccesses authority t copyByte (data j) := by
      refine ⟨?_, ?_⟩
      · rw [show t.rip = s.rip from p.rip]
        exact fetch
      · intro a seen addr hit
        by_cases active : j < width
        · simp only [data, copyData, if_pos active, List.mem_cons, List.not_mem_nil, or_false] at seen
          rcases seen with h | h <;> subst a
          · rw [single_byte hit]; exact read j active
          · rw [single_byte hit]; exact write j active
        · simp [data, copyData, active] at seen
    have one : LinkedReplay (PointArgs.family image base) authority t
        [(t.rip,copyByte,data j)] (step copyByte t) :=
      .step (r := ()) p.live (Crypto.X86_64.FieldReplay.fetch_loaded
        (earlier.keeps_code text code) (p.rip.trans pc) small site) .copy observed rights (.nil _)
    rw [show t.rip = s.rip from p.rip] at one
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact earlier.append one

#print axioms copy_fetched
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Move
