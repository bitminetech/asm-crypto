import Proofs.KzgProofImpl.RISCVFront
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.G1Lincomb (FrameFit)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants dataGrants_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
open Crypto.Kzg.BatchInverse (load_same)
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)
open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.X25519.Invert.RISCV64 (DataGrants dataGrants_append)
open Crypto.X25519.Invert.RISCV64 (DataGrants dataGrants_append)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.RISCV64 (Addr)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
private theorem capture_ok : Crypto.RISCV64.Linked.checkFragment referenceImages () 0 capture = true := by decide +kernel

theorem Ready.saveArea {s : CPU} (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p := h.layout.good.inside _ _ (by simp only [Context.frame,layoutAt,Stack.bytes];decide) p hp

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
  have addr : Crypto.Poly1305.RISCV64.reservedStack s 0 + Crypto.Poly1305.RISCV64.savedOffset 0 slot =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index) := by
    unfold Crypto.Poly1305.RISCV64.savedOffset
    rw [BitVec.ofNat_add]
    change s.reg 2#5 - 112#64 + (0#64 + BitVec.ofNat 64 (8 * slot.index)) = _
    bv_omega
  rw [addr]
  exact canWrite ⟨slot.index, bounds _ inside⟩

theorem saved_frame (s : CPU) (space : FrameFit (layoutAt s)) :
    Outside (layoutAt s).savedArea s.mem (saved s).mem := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  rw [(save_effect s).memory]
  exact writeWords_outside _ _ _ 13 p (Nat.le_trans (by decide : 13*8 ≤ 112) delta)


theorem Ready.outside (h : Ready c c.entry) : Outside c.frame.area (view c.entry) (savedMemory c.entry) :=
  (saved_frame _ h.layout.good).widen h.saveArea

theorem Ready.saveWrite (h : Ready c c.entry) (j : Fin 13) :
    (Access.write (c.entry.reg 2#5 - 112#64 + BitVec.ofNat 64 (8*j.val)) .double).permitted c.entry.mem = true := by
  have w := caller_region_write _ _ (save_valid h.layout.good)
    (fun p hp => h.write p (.inl (h.saveArea p hp))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [h.layout.good.saved_eq] at w
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,w⟩
  have eq := h.layout.stack
  change (c.entry.reg 2#5 - 112#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Ready.captureRights (h : Ready c c.entry) : DataGrants capture c.entry := by
  rw [capture_bytes,dataGrants_append]
  exact ⟨save_grants _ h.saveWrite,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

def captured (s : CPU) := execute capture s
def entryEvents (s : CPU) := observations capture s
def Live (s : CPU) := True


theorem Ready.entrance (h : Ready c c.entry) :
    c.Path c.entry (entryEvents c.entry) (captured c.entry) :=
  embed_main (fragment_replay (fragment c.entry 0 capture capture_ok) (by simp [imagesAt]) h.main
    h.exec h.captureRights)

theorem Ready.activated (h : Ready c c.entry) (e : Initialized c.entry u)
    (p : c.Path c.entry (entryEvents c.entry) u) :
    Active c u ∧ Outside c.frame.area (view c.entry) (view u) := by
  have away : Outside c.frame.area (view c.entry) (view u) := by
    unfold view
    rw [e.memory]
    exact h.outside
  refine ⟨⟨h.next p (fun q hq _ => away q hq),?_⟩,away⟩
  intro q _
  rw [e.memory];rfl

theorem Ready.reserve (h : Ready c c.entry) (_alive : Live c.entry) :
    c.Path c.entry (entryEvents c.entry) (captured c.entry) ∧
    Initialized c.entry (captured c.entry) ∧ Active c (captured c.entry) ∧
    Outside c.frame.area (view c.entry) (view (captured c.entry)) :=
  ⟨h.entrance,initial_effect c.entry,h.activated (initial_effect c.entry) h.entrance⟩

end Crypto.Kzg.ProofImpl.RISCV64
