import Proofs.Ed25519Verify.RISCV64RootMemory
import Proofs.Ed25519Sign.RISCV64Reduce

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Ed25519.PointDecode.RISCV64 (LinkedFields linkedAreas SourceSlot literalArea literalValue fieldOperations)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PointEncode.RISCV64 (heldField)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)

theorem ReadArea.advance {scope : BorrowScope} {s out : CPU} {env tick m events next r}
    (inArea : ReadArea scope s r) (run : Progress scope env tick m s events next out) :
    ReadArea scope out r :=
  ⟨inArea.ram, inArea.holds, fun p h => run.ran.keepsReadable (inArea.holds p h) (inArea.read p h)⟩

theorem ReadArea.kept {scope : BorrowScope} {s out : CPU} {env tick m events next r}
    (inArea : ReadArea scope s r) (run : Progress scope env tick m s events next out)
    (away : ∀ p, r.Contains p → ¬scope.exclusive p) :
    ∀ p, r.Contains p → out.mem.cells p = s.mem.cells p := by
  intro p h
  exact run.ran.keepsCell (inArea.holds p h)
    (fun e he a ha w => away p h ((run.access e he a ha).2.1 p w))

theorem ReadArea.region {scope : BorrowScope} {s : CPU} {r : Region} {p : Addr}
    (t : ReadArea scope s r) (point : r.Contains p) : RAMWindow p 1 :=
  Crypto.Ed25519.Sign.RISCV64.Reduce.byteRAM t.ram point

theorem DecoderImages.advance {base : Addr} {scope : BorrowScope} {s out : CPU} {text : Region}
    {env tick m events next}
    (images : DecoderImages base scope s text)
    (run : Progress scope env tick m s events next out)
    (away : ∀ p, text.Contains p → ¬scope.exclusive p) :
    DecoderImages base scope out text := by
  have code {address : Addr} {size : Nat} {image : List (Array UInt8)}
      (t : CallerText image address size s) (inside : (⟨address, size⟩ : Region) ∈ linkedAreas base) :
      CallerText image address size out := by
    apply text_after run t
    · intro i hi
      exact images.codeHeld _ (images.codeInside _ inside _ (caller_region_contains_offset ⟨address, size⟩ t.ram.noWrap i hi))
    · intro i hi
      exact away _ (images.codeInside _ inside _ (caller_region_contains_offset ⟨address, size⟩ t.ram.noWrap i hi))
  refine {
    linked := ⟨code images.linked.wrapper ?_, code images.linked.addition ?_,
      code images.linked.subtraction ?_, code images.linked.freeze ?_,
      code images.linked.multiplication ?_, code images.linked.power ?_⟩
    codeInside := images.codeInside, codeRAM := images.codeRAM, codeHeld := images.codeHeld
    literals := fun o h => (images.literals o h).advance run, literalInside := images.literalInside
    exactLiterals := ?_ } <;>
      try simp only [linkedAreas, List.mem_cons, List.mem_singleton, true_or, or_true]
  intro o slot
  let literal := images.literals o slot
  refine (heldField literal.ram.noWrap rfl (literal.kept run ?_)).trans (images.exactLiterals o slot)
  exact fun p h => away p (images.literalInside o slot p h)

end Crypto.Ed25519.Verify.RISCV64
