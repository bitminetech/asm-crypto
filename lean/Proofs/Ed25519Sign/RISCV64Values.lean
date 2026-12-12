import Proofs.Ed25519Sign.RISCV64ChildStage
import Proofs.Ed25519Sign.ReferenceBridge

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def BytesAt {n : Nat} (s : CPU) (address : Addr) (bytes : Vector UInt8 n) : Prop :=
  ∀ i : Fin n, s.mem.read8 (address + BitVec.ofNat 64 i.val) = bytes[i.val].toBitVec

def FrameBytes {n : Nat} (root s : CPU) (off : Nat) (bytes : Vector UInt8 n) : Prop :=
  BytesAt s (frameBase root + BitVec.ofNat 64 off) bytes

theorem FrameBytes.kept {base root scope before out n off} {bytes : Vector UInt8 n} (haveBytes : FrameBytes root before off bytes)
    (layout : RootLayout base root scope) (fit : off + n ≤ 1952)
    {written : Addr → Prop}
    (memory : ∀ p, scope.protected p → ¬written p → out.mem.read8 p = before.mem.read8 p)
    (apart : ∀ p, (regionSlice (rootFrame root) off n).Contains p → ¬written p) :
    FrameBytes root out off bytes := by
  intro i
  have space : (regionSlice (rootFrame root) off n).Valid :=
    regionSlice_valid _ _ _ layout.expand.stack.noWrap fit
  have hit := caller_region_contains_offset (regionSlice (rootFrame root) off n) space i.val i.isLt
  exact (memory _ (.inr (layout.expand.inside fit hit)) (apart _ hit)).trans (haveBytes i)

theorem FrameBytes.apart {base root scope p} (layout : RootLayout base root scope) (off len start size : Nat)
    (fitA : off + len ≤ 1952) (fitB : start + size ≤ 1952)
    (separation : off + len ≤ start ∨ start + size ≤ off)
    (a : (regionSlice (rootFrame root) off len).Contains p)
    (b : (regionSlice (rootFrame root) start size).Contains p) : False := by
  rcases separation with h | h
  · exact regionSlices_disjoint (rootFrame root) off len start size layout.expand.stack.noWrap h fitB p ⟨a, b⟩
  · exact regionSlices_disjoint (rootFrame root) start size off len layout.expand.stack.noWrap h fitA p ⟨b, a⟩

theorem workspace {root : CPU} (offset : Nat) :
    frameBase root + BitVec.ofNat 64 (1360 + offset) =
      root.reg 2#5 - 592#64 + BitVec.ofNat 64 offset := by
  rw [BitVec.ofNat_add]
  unfold frameBase
  bv_omega

theorem BytesAt.ofReader {s : CPU} {address : Addr} {n : Nat} {bytes : Vector UInt8 n}
    (value : (Vector.ofFn fun i : Fin n => UInt8.ofBitVec (s.mem.read8 (address + BitVec.ofNat 64 i.val))) = bytes) :
    BytesAt s address bytes := by
  intro i
  have same := congrArg (fun x : Vector UInt8 n => x[i.val].toBitVec) value
  simpa only [Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec] using same

theorem BytesAt.reader {s : CPU} {address : Addr} {n : Nat} {bytes : Vector UInt8 n}
    (value : BytesAt s address bytes) :
    (Vector.ofFn fun i : Fin n => UInt8.ofBitVec (s.mem.read8 (address + BitVec.ofNat 64 i.val))) = bytes := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, value ⟨i, hi⟩, UInt8.ofBitVec_toBitVec]

end Crypto.Ed25519.Sign.RISCV64
