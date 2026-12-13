import Proofs.Ed25519Verify.RISCV64DecoderSites
import Proofs.Ed25519PointDecode.RISCV64Ambient
import Proofs.RISCV64.Generated.SailEd25519VerifyDecoderPowerDecode

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText nativeInstruction decodeNative)
open Crypto.Ed25519.PointDecode.RISCV64
open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.Keccak256 (byteLength)
open private liftPoly polyProjection from Proofs.Ed25519PublicKey.RISCV64BorrowedSegments

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem promote_decode {image : List (Array UInt8)} {m : Machine} {i : Nat}
    (legacy : ChunkImageDecodeAt polyInstruction decodeChunk image m i)
    (compatible : (decodeChunk image[i]!).map liftPoly = decodeNative image[i]!) :
    ChunkImageDecodeAt nativeInstruction decodeNative image m i := by
  obtain ⟨w, ast, op, decoded, project, same⟩ := legacy
  exact ⟨w, ast, liftPoly op, decoded, polyProjection _ _ project,
    by rw [← compatible, same]; rfl⟩

private theorem promote_image {image : List (Array UInt8)} {m : Machine} {i : Nat}
    (legacy : ChunkImageDecodeAt polyInstruction decodeChunk image m i)
    (inside : i < image.length)
    (compatible : image.all (fun chunk => decide ((decodeChunk chunk).map liftPoly = decodeNative chunk)) = true) :
    ChunkImageDecodeAt nativeInstruction decodeNative image m i :=
  promote_decode legacy (of_decide_eq_true (List.all_eq_true.mp compatible _ (by
    rw [getElem!_pos image i inside]; exact List.getElem_mem _)))

private theorem addition_decode (m : Machine) (profile : DecodeProfile m) (i : Nat)
    (fit : i < Crypto.Ed25519.Add.RISCV64.instructions.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative Crypto.Ed25519.Add.RISCV64.instructions m i := by
  apply promote_image _ fit (by decide +kernel)
  apply ed25519addDecodeAtStarts m profile
  rw [← Option.some.inj ed25519addDecodeStartsComplete]
  exact List.mem_range.mpr fit

private theorem subtraction_decode (m : Machine) (profile : DecodeProfile m) (i : Nat)
    (fit : i < Crypto.Ed25519.Sub.RISCV64.instructions.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative Crypto.Ed25519.Sub.RISCV64.instructions m i := by
  apply promote_image _ fit (by decide +kernel)
  have all : edSubStarts0 ++ edSubStarts1 ++ edSubStarts2 ++ edSubStarts3 =
      List.range Crypto.Ed25519.Sub.RISCV64.instructions.length := by decide +kernel
  have selected := List.mem_range.mpr fit
  rw [← all, List.mem_append, List.mem_append, List.mem_append] at selected
  rcases selected with ((aa | bb) | cc) | dd
  · exact edSubDecodePart0 m profile _ aa
  · exact edSubDecodePart1 m profile _ bb
  · exact edSubDecodePart2 m profile _ cc
  · exact edSubDecodePart3 m profile _ dd

private theorem freeze_decode (m : Machine) (profile : DecodeProfile m) (i : Nat)
    (fit : i < Crypto.Ed25519.Freeze.riscvInstructions.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative Crypto.Ed25519.Freeze.riscvInstructions m i := by
  apply promote_image _ fit (by decide +kernel)
  apply ed25519FreezeDecode m profile
  have all : ed25519FreezeStarts = List.range Crypto.Ed25519.Freeze.riscvInstructions.length := by decide +kernel
  rw [all]
  exact List.mem_range.mpr fit

private theorem multiplication_decode (m : Machine) (profile : DecodeProfile m) (i : Nat)
    (fit : i < Crypto.Ed25519.FeMul.RISCV64.instructions.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative Crypto.Ed25519.FeMul.RISCV64.instructions m i := by
  apply promote_image _ fit (by decide +kernel)
  apply ed25519femulDecodeAtStarts m profile
  rw [← Option.some.inj ed25519femulDecodeStartsComplete]
  exact List.mem_range.mpr fit

private theorem power_decode (m : Machine) (profile : DecodeProfile m) (i : Nat)
    (fit : i < Crypto.Ed25519.FePow.RISCV64.instructions.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative Crypto.Ed25519.FePow.RISCV64.instructions m i := by
  apply ed25519verifydecoderpowerDecodeAtStarts m profile
  rw [← Option.some.inj ed25519verifydecoderpowerDecodeStartsComplete]
  exact List.mem_range.mpr fit

private theorem wrapper_text {base : Addr} {s : CPU} (text : CallerText linkedText base 590 s) :
    CallerText instructions base 590 s := by
  refine ⟨?_, text.ram, text.exec, by decide +kernel⟩
  intro i hi
  have small : i < byteLength linkedText := by
    have one : byteLength linkedText = 590 := by decide +kernel
    have two : byteLength instructions = 588 := by decide +kernel
    omega
  rw [text.loaded i small]
  unfold linkedText
  rw [List.flatMap_append]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by exact hi)]
  rw [List.getElem!_eq_getElem?_getD]

structure DecoderImagesHeld (base : Addr) (scope : BorrowScope) (s : CPU) where
  wrapper : PlatformImage scope s instructions base 590
  add : PlatformImage scope s Crypto.Ed25519.Add.RISCV64.instructions (childBase base .add) 170
  sub : PlatformImage scope s Crypto.Ed25519.Sub.RISCV64.instructions (childBase base .sub) 200
  freeze : PlatformImage scope s Crypto.Ed25519.Freeze.riscvInstructions (childBase base .freeze) 186
  mul : PlatformImage scope s Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .mul) 670
  power : PlatformImage scope s Crypto.Ed25519.FePow.RISCV64.instructions (childBase base .pow) 196

def DecoderImagesHeld.ofGeometry {base scope s} (g : CallerGeometry base scope s)
    (fixed : ∀ r ∈ linkedAreas base, ∀ p, r.Contains p → ¬scope.exclusive p) : DecoderImagesHeld base scope s := by
  have w : (⟨base, 590⟩ : Region) ∈ linkedAreas base := by simp [linkedAreas]
  have a : (⟨childBase base .add, 170⟩ : Region) ∈ linkedAreas base := by simp [linkedAreas]
  have b : (⟨childBase base .sub, 200⟩ : Region) ∈ linkedAreas base := by simp [linkedAreas]
  have f : (⟨childBase base .freeze, 186⟩ : Region) ∈ linkedAreas base := by simp [linkedAreas]
  have m : (⟨childBase base .mul, 670⟩ : Region) ∈ linkedAreas base := by simp [linkedAreas]
  have e : (⟨childBase base .pow, 196⟩ : Region) ∈ linkedAreas base := by simp [linkedAreas]
  have held (r : Region) (h : r ∈ linkedAreas base) (p : Addr) (hp : r.Contains p) : scope.protected p :=
    .inl (g.codeScope r h p hp)
  refine ⟨⟨wrapper_text g.linked.wrapper, held _ w, fixed _ w, Crypto.Ed25519.PointDecode.RISCV64.sail_decode, ?_⟩,
    ⟨g.linked.addition, held _ a, fixed _ a, addition_decode, ?_⟩,
    ⟨g.linked.subtraction, held _ b, fixed _ b, subtraction_decode, ?_⟩,
    ⟨g.linked.freeze, held _ f, fixed _ f, freeze_decode, ?_⟩,
    ⟨g.linked.multiplication, held _ m, fixed _ m, multiplication_decode, ?_⟩,
    ⟨g.linked.power, held _ e, fixed _ e, power_decode, ?_⟩⟩ <;>
      intro r h <;> rcases h with rfl | rfl <;> decide +kernel

end Crypto.Ed25519.Verify.RISCV64
