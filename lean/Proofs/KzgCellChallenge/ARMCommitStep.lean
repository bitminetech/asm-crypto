import Proofs.KzgCellChallenge.ARMAddresses
import Proofs.KzgCellChallenge.ARMAdvance
import Proofs.KzgCellChallenge.ARMFixedCopy
import Proofs.Poly1305.ARM64Replay

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.ARM64 (run_append)

def commitmentBody := loadCommitment ++ copyFixed48 ++ advance .commitments

theorem exact_commitment_body (image : Image) :
    decodeRange image 136 11 = some commitmentBody := by
  cases image <;> decide +kernel

structure CommitmentReady (s : State) : Prop where
  loadTable : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true
  loadPointer : s.mem.canRead (tableEntry s) 8 = true
  copy : FixedCopyGrants (runDecoded loadCommitment s)

def commitmentAddress (s : State) : BitVec 64 := s.mem.read64 (tableEntry s)

structure CommitmentBodyResult (s t : State) : Prop where
  pc : t.pc = s.pc - 8#64
  cursor : t.readReg64 .x24 = s.readReg64 .x24 + 48#64
  index : t.readReg64 .x25 = s.readReg64 .x25 + 1#64
  preserved : ∀ r : Reg, r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x24 → r ≠ .x25 →
    t.readReg64 r = s.readReg64 r
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = writeWords s.mem (s.readReg64 .x24)
    (fun i => s.mem.read64 (commitmentAddress s + BitVec.ofNat 64 (8 * i))) 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem commitment_effect (s : State) (rights : CommitmentReady s) :
    CommitmentBodyResult s (runDecoded commitmentBody s) := by
  let ptr := runDecoded loadCommitment s
  let copied := runDecoded copyFixed48 ptr
  let next := runDecoded (advance .commitments) copied
  obtain ⟨src, pm, pp, ps, pl, keptPtr⟩ := load_commitment s rights.loadTable rights.loadPointer
  obtain ⟨cp, cm, cs, cl, keptCopy⟩ := copy48_effect ptr rights.copy
  have ad := advance_effect .commitments copied
  unfold commitmentBody
  rw [run_append, run_append]
  change CommitmentBodyResult s next
  refine ⟨?_, ?_, ?_, ?_, ad.stack.trans (cs.trans ps), ad.live.trans (cl.trans pl), ?_⟩
  · rw [ad.pc, cp, pp]
    change s.pc + 8#64 + 24#64 + (-40#64) = s.pc - 8#64
    bv_omega
  · rw [ad.cursor, keptCopy _ (by decide) (by decide), keptPtr _ (by decide)]
  · rw [ad.index, keptCopy _ (by decide) (by decide), keptPtr _ (by decide)]
  · intro r a b c d e
    exact (ad.preserved _ d e).trans ((keptCopy _ b c).trans (keptPtr _ a))
  · rw [ad.memory, cm, keptPtr _ (by decide)]
    unfold sourceWord commitmentAddress
    rw [src, pm]

end Crypto.Kzg.CellChallenge.ARM64
