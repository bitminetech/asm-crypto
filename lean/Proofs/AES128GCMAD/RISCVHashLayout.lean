import Proofs.AES128GCMAD.RISCVPayload
import Proofs.AES128GCMAD.RISCVInitialMemory
import Proofs.AES128GHASH.RISCV64.CallReplay

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)

def hashStack (s : CPU) : Region := regionSlice (callStack s) 640 32

structure PlacedHash {base : Addr} (call : Invocation base) (source : Region) (resume : Nat) (s : CPU) : Prop where
  pc : s.pc = hashBase base
  link : s.reg 1#5 = wrapperPC base resume
  stack : s.reg 2#5 = wrapperStack call.cpu
  state : s.reg 10#5 = wrapperStack call.cpu + 768#64
  key : s.reg 11#5 = wrapperStack call.cpu + 704#64
  input : s.reg 12#5 = source.base
  count : (s.reg 13#5).toNat = source.bytes
  work : WorkRegisters call s
  payload : s.reg 23#5 = (ciphertextPayload call).base

theorem hash_aligned {base : Addr} (call : Invocation base) : (hashBase base).toNat % 2 = 0 :=
  aligned_offset _ ghashOffset 2 (by decide) call.aligned (by decide)

theorem hash_loaded {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) : AES128GHASH.RV64.loaded (hashBase base) s :=
  path.keeps_code call.hashCode call.hashPlacement

theorem hash_fetch {base : Addr} (call : Invocation base) {s : CPU}
    (place : ChunkCodePlacement AES128GHASH.RV64.imageBytes (hashBase base) s.mem) :
    CodeGrants AES128GHASH.RV64.imageBytes (hashBase base) s := by
  refine ⟨hash_aligned call, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fit
  exact (allPerm_true_iff _ _ _ _).mp place.executable i (by omega)

structure HashSource {base : Addr} (call : Invocation base) (r : Region) : Prop where
  valid : r.Valid
  readable : ∀ p, r.Contains p → call.cpu.mem.canRead p 1 = true
  stack : (hashStack call.cpu).Disjoint r
  state : (workSlot call.cpu 768 16).Disjoint r

set_option maxRecDepth 10000 in
def serial_hash {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)} {r : Region} {resume : Nat}
    (path : NativePath call call.cpu prior s) (placed : PlacedHash call r resume s) (source : HashSource call r)
    (even : resume % 2 = 0) : AES128GHASH.RV64.SerialInvocation (hashBase base) := by
  have stk : AES128GHASH.RV64.frameRegion s = hashStack call.cpu := by
    rw [AES128GHASH.RV64.frameRegion, Crypto.HMACSHA256.stackRegion, placed.stack, workspace_address]
    simp [hashStack, regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have y : AES128GHASH.RV64.stateRegion s = workSlot call.cpu 768 16 := by
    rw [AES128GHASH.RV64.stateRegion, placed.state]; rfl
  have h : AES128GHASH.RV64.keyRegion s = workSlot call.cpu 704 16 := by
    rw [AES128GHASH.RV64.keyRegion, placed.key]; rfl
  have input : AES128GHASH.RV64.sourceRegion s = r := by
    rw [AES128GHASH.RV64.sourceRegion, AES128GHASH.RV64.count, placed.count, placed.input]
  have frame := stack_slot call 640 32 (by decide)
  have frameContains (p : Addr) (hit : (AES128GHASH.RV64.frameRegion s).Contains p) : (callStack call.cpu).Contains p :=
    frame.2 p (show (hashStack call.cpu).Contains p from stk ▸ hit)
  have state := work_slot_geometry call 768 16 (by decide)
  have key := work_slot_geometry call 704 16 (by decide)
  have available : 32 ≤ (s.reg 2#5).toNat := by
    rw [placed.stack, workspace_nat call]
    have := call.stackAvailable
    omega
  have link : (s.reg 1#5).toNat % 2 = 0 := by
    rw [placed.link, wrapperPC]
    exact aligned_offset _ resume 2 (by decide) call.aligned even
  have apart (off len : Nat) (fit : off + len ≤ 928) : (hashStack call.cpu).Disjoint (workSlot call.cpu off len) := by
    rw [hashStack, work_slot_position]
    exact regionSlices_disjoint _ 640 32 _ _ call.stackAccess.valid (by omega)
      (by change 672 + off + len ≤ 1600; omega)
  have read (p : Addr) (hit : (callStack call.cpu).Contains p) := path.keeps_read p (call.stackAccess.bytes p hit)
  have write (p : Addr) (hit : (callStack call.cpu).Contains p) := path.keeps_write p (call.stackAccess.writes p hit)
  refine ⟨s, placed.pc, link, hash_loaded call path, hash_fetch call (path.keeps_placement call.hashPlacement),
    available, placed.stack ▸ workspace_aligned call, y ▸ state.1, h ▸ key.1, input ▸ source.valid,
    ?_, ?_, fun p h => read p (frameContains p h), fun p h => write p (frameContains p h),
    fun p hit => read p (state.2 p (y ▸ hit)), fun p hit => write p (state.2 p (y ▸ hit)),
    fun p hit => read p (key.2 p (h ▸ hit)), fun p hit => path.keeps_read p (source.readable p (input ▸ hit))⟩
  · rw [stk, y]
    exact apart 768 16 (by decide)
  · intro p exclusive shared
    rcases exclusive with yHit | stHit
    · rcases shared with keyHit | srcHit | imageHit
      · exact workspace_disjoint call 704 16 768 16 (by decide) (by decide) p ⟨h ▸ keyHit, y ▸ yHit⟩
      · exact source.state p ⟨y ▸ yHit, input ▸ srcHit⟩
      · exact call.separate p (.inl (state.2 p (y ▸ yHit))) (.inr (.inr (.inr (.inr (.inr (.inl imageHit))))))
    · rcases shared with keyHit | srcHit | imageHit
      · exact apart 704 16 (by decide) p ⟨stk ▸ stHit, h ▸ keyHit⟩
      · exact source.stack p ⟨stk ▸ stHit, input ▸ srcHit⟩
      · exact call.separate p (.inl (frameContains p stHit)) (.inr (.inr (.inr (.inr (.inr (.inl imageHit))))))

end Crypto.AES128GCMAD.RISCV64
