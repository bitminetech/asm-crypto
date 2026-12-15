import Proofs.Secp256k1ECDH.X86AffineGeometry

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- The nested modular-power code regions must themselves be valid. -/
structure AffineCodeExtents (base : Val) : Prop where
  power : (Crypto.Secp256k1.ModPow.X86_64.codeRegion
    (PointAffine.X86_64.powerBase (affineBase base))).Valid
  multiply : (Crypto.Secp256k1.ModPow.X86_64.childCodeRegion
    (PointAffine.X86_64.powerBase (affineBase base))).Valid

theorem affine_child_invocation {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    {events : List Crypto.X86_64.Event} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (lit : TableValues base s) (extents : AffineCodeExtents base)
    (yes : valid (inputValue s) = true) (r : PointMul.X86_64.Result (mulEntered s) t q)
    (path : LinkedReplay (family base) a s events t) :
    PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t) := by
  have e := enter_affine c place yes r
  have replay := affine_call_replay c place yes r path
  obtain ⟨stackRead, stackWrite, returns, input, outputRead, output, stackReturn,
    stackInput, stackOutput, outputReturn⟩ := affine_buffers c place yes r
  obtain ⟨table, exp, stackTable, stackExponent, outputTable, outputExponent⟩ :=
    affine_table_authorities c place yes r
  obtain ⟨primeWord, inverseWord, oneWord, exponentWord⟩ := affine_table_values c place lit yes r
  obtain ⟨stackAvailable, stackAlignment⟩ := affine_stack_geometry c place yes r
  refine {
    pc := e.pc
    live := e.live
    stackAvailable := stackAvailable
    stackAlignment := stackAlignment
    returnCanonical := ?_
    powerCanonical := ?_
    powerReturnCanonical := ?_
    input := input
    output := output
    outputRead := outputRead
    stackRead := stackRead
    stackWrite := stackWrite
    returns := returns
    table := table
    exp := exp
    stackInput := stackInput
    stackOutput := stackOutput
    stackTable := stackTable
    stackExponent := stackExponent
    stackReturn := stackReturn
    outputReturn := outputReturn
    outputTable := outputTable
    outputExponent := outputExponent
    separated := affine_ordered_reads c place yes r
    code := ?_
    access := fun image => ⟨(c.executable (.affine image)).code, (c.executable (.affine image)).separate⟩
    powerCodeValid := extents.power
    multiplyCodeValid := extents.multiply
    primeWord := primeWord
    inverseWord := inverseWord
    oneWord := oneWord
    exponentWord := exponentWord
    canonical := affine_canonical c place yes r }
  · change canonical ((affineEntered t).mem.readSize .q ((affineEntered t).regs.get .rsp)) = true
    rw [e.link]
    exact place.canonicalCode _ (by decide +kernel)
  · unfold PointAffine.X86_64.powerBase affineBase
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact place.canonicalCode _ (by decide +kernel)
  · unfold affineBase
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact place.canonicalCode _ (by decide +kernel)
  · intro image
    have rights := c.executable (.affine image)
    exact replay.keeps_code ⟨rights.code, rights.separate⟩ (c.code (.affine image))

end Crypto.Secp256k1.ECDH.X86_64
