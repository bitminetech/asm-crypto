import Proofs.KzgQuotientInDomain.RISCVFinish
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

variable {c : Context} {s t : CPU}

open Crypto.X25519.Invert.RISCV64 (DataGrants dataGrants_append)
theorem Ready.saveWrite (h : Ready c c.entry) (j : Fin 13) :
    (Access.write (c.entry.reg 2#5 - 112#64 + BitVec.ofNat 64 (8*j.val)) .double).permitted c.entry.mem = true := by
  have w := caller_region_write _ _ (save_valid h.layout.good)
    (fun p hp => h.write p (.inl (h.saveArea p hp))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [h.layout.good.saved_eq] at w
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,w⟩
  have eq := h.layout.stack
  change (c.entry.reg 2#5 - 176#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega


theorem Ready.captureRights (h : Ready c c.entry) : DataGrants setup c.entry := by
  rw [capture_bytes,dataGrants_append]
  exact ⟨BatchInverse.RISCV64.save_grants _ h.saveWrite,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

def reserved (s : CPU) := execute setup s
def entryEvents (s : CPU) := observations setup s
def Live (s : CPU) := True

theorem Ready.reserve (h : Ready c c.entry) (_alive : Live c.entry) :
    c.Path c.entry (entryEvents c.entry) (reserved c.entry) ∧
    Initialized c.entry (reserved c.entry) ∧ Active c (reserved c.entry) ∧
    Outside c.frame.area (view c.entry) (view (reserved c.entry)) := by
  have e := initial_effect c.entry
  have p : c.Path c.entry (entryEvents c.entry) (reserved c.entry) :=
    embed_main (fragment_replay (fragment _ _ _ fragments.setupOK) (by simp [imagesAt]) h.main
      h.exec h.captureRights)
  have good := h.layout.good
  have away : Outside c.frame.area (view c.entry) (view (reserved c.entry)) := by
    unfold view reserved
    rw [e.memory]
    intro q hq
    apply BatchInverse.RISCV64.saved_frame _ (subframe good)
    intro hit
    apply hq
    apply h.saveArea
    rw [(subframe good).saved_eq] at hit
    rw [good.saved_eq]
    exact hit
  refine ⟨p,e,⟨h.next p (fun q hq _ => away q hq),?_⟩,away⟩
  intro q _
  unfold reserved
  rw [e.memory]
  rfl

end Crypto.Kzg.QuotientInDomain.RISCV64
