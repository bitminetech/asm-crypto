import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptCopy
import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeCall
import Proofs.KzgCellChallenge.X86CopyTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copySteps_prefix copyData copyEvents localAccesses)

open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.X86_64 (byteView)
open Crypto.Kzg.CellChallenge.X86_64 (copy_result CopyResult)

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

theorem copy_fetched {image : List (Array UInt8)} {base : Val} {authority : Authority} (s : Cpu) {off : Nat}
    (site : Crypto.X86_64.FieldReplay.decodeAt decodeChunk image off = some copyByte)
    (small : off < 2^64)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority image base authority) (code : loaded image base s)
    (fetch : ∀ p, DataByte ⟨false, s.rip, 2⟩ p → canonical p = true ∧ authority.executable p)
    (live : s.ms = none) (direction : s.flags.df = false)
    (length : s.regs.get .rcx = BitVec.ofNat 64 48)
    (separated : ∀ j < 48, 48 ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - s.regs.get .rdi).toNat)
    (read : ∀ j < 48, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < 48, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 j)) :
    LinkedReplay (PointArgs.family image base) authority s (copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) 48)
      (copySteps s (48 + 1)) := by
  have bound : 48 < 2 ^ 64 := by decide
  let data := copyData (s.regs.get .rsi) (s.regs.get .rdi) 48
  suffices ∀ n ≤ 48 + 1, LinkedReplay (PointArgs.family image base) authority s
      ((List.range n).map (fun j => (s.rip, copyByte, data j))) (copySteps s n) from this _ (Nat.le_refl _)
  intro n bounded
  induction n with
  | zero => exact .nil _
  | succ j ih =>
    have current : j ≤ 48 := by omega
    have earlier := ih (by omega)
    have p := copySteps_prefix s 48 j live direction length bound separated current
    let t := copySteps s j
    have source : t.regs.get .rsi = _ := p.source
    have dest : t.regs.get .rdi = _ := p.dest
    have observed : localAccesses t copyByte = some (data j) := by
      have empty := remaining_zero p.remaining bound current
      by_cases active : j < 48
      · have nz : t.regs.get .rcx ≠ 0#64 := fun h => empty.mp h active
        simp only [localAccesses, copyByte, data, copyData, if_neg nz, if_pos active, source, dest]
      · have eq : t.regs.get .rcx = 0#64 := empty.mpr active
        simp only [localAccesses, copyByte, data, copyData, if_pos eq, if_neg active]
    have rights : Crypto.HMACSHA256.X86_64.PermittedAccesses authority t copyByte (data j) := by
      refine ⟨?_, ?_⟩
      · rw [show t.rip = s.rip from p.rip]
        exact fetch
      · intro a seen addr hit
        by_cases active : j < 48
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


theorem copied (s : Cpu) {r : PointRow} (v : r.Valid)
    (live : s.ms = none) (direction : s.flags.df = false)
    (count : s.regs.get .rcx = 48#64) (src : s.regs.get .rsi = r.source.base)
    (dst : s.regs.get .rdi = (Transcript.dest r).base) :
    Transcript.Copied r (byteView s.mem) (byteView (copySteps s 49).mem) := by
  have sep := Transcript.apart v
  rw [← src,← dst] at sep
  have h := copy_result .commitment s live direction count sep
  apply Transcript.copied v
  · intro p away
    rw [← dst] at away
    exact congrArg (fun b => some (none,b)) (h.frame p away)
  · intro i lt
    rw [← dst,← src,Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read]
    exact h.bytes i lt

#print axioms copy_fetched
#print axioms copied
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy
