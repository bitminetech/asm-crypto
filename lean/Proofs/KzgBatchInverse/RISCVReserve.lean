import Proofs.KzgBatchInverse.RISCVUnit

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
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

def capture := saveCode ++ pointers
def reserved (s : CPU) := execute capture s

theorem capture_ok (entry : CPU) : checkFragment (imagesAt entry) .main 0 capture = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 0 capture = true
  decide +kernel

theorem Ready.saveArea (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p :=
  h.layout.good.inside _ _ (by simp only [Context.frame,layoutAt,Stack.bytes]; decide) p hp

open Crypto.X25519.Invert.RISCV64 (DataGrants dataGrants_append)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.RISCV64 (Addr)

theorem grants_liftPoly (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (data : Crypto.Poly1305.RISCV64.DataGrants ops s) : DataGrants (liftPoly ops) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op ops ih =>
    exact ⟨data.1, ih _ data.2⟩

theorem save_grants (s : CPU) (canWrite : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true) :
    DataGrants saveCode s := by
  apply grants_liftPoly
  apply Crypto.Poly1305.RISCV64.data_grants_of_events
  rw [Crypto.Poly1305.RISCV64.caller_enter_data]
  intro access present
  obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp present
  have bounds : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have addr : Crypto.Poly1305.RISCV64.reservedStack s 64 + Crypto.Poly1305.RISCV64.savedOffset 64 slot =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index) := by
    unfold Crypto.Poly1305.RISCV64.savedOffset
    rw [BitVec.ofNat_add]
    change s.reg 2#5 - 176#64 + (64#64 + BitVec.ofNat 64 (8 * slot.index)) = _
    bv_omega
  rw [addr]
  exact canWrite ⟨slot.index, bounds _ inside⟩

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

theorem Ready.countRead (h : Ready c c.entry) :
    (Access.read (c.entry.reg 11#5) .double).permitted (savedMemory c.entry) = true := by
  have a := caller_region_read _ _ h.layout.valid.length (fun p hp => h.read p (.inl (.inr hp))) 0 8 le_rfl
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at a
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨h.layout.aligned.2.1,?_⟩
  rw [savedMemory,(save_effect _).memory]
  exact writeWords_canRead _ _ _ _ _ _ a

theorem pointers_grants (s : CPU)
    (r : (Access.read (s.reg 11#5) .double).permitted s.mem = true) :
    DataGrants pointers s := by
  simpa (config := {decide := true}) [pointers,DataGrants,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write] using r

theorem Ready.captureRights (h : Ready c c.entry) : DataGrants capture c.entry := by
  rw [capture,dataGrants_append]
  refine ⟨save_grants _ h.saveWrite,pointers_grants _ ?_⟩
  change (Access.read ((saved c.entry).reg 11#5) .double).permitted (saved c.entry).mem = true
  rw [(save_effect c.entry).output]
  exact h.countRead

end Crypto.Kzg.BatchInverse.RISCV64
