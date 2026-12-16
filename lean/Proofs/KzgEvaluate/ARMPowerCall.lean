import Proofs.KzgEvaluate.ARMPowerGeometry
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.ARM64 (baseRegion exponentRegion resultRegion scratchRegion)
open Crypto.Kzg.FrPow.ARM64 (Invocation)
open Crypto.Kzg.FrInverse (encoded_canonical)
open Crypto.Kzg.FrSub (modulus)

theorem Launch.powInvocation (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x) :
    ∃ z : Invocation c.powBase, z.cpu = t := by
  have a := h.active.ready
  have l := a.layout
  have table := a.tables
  have g := l.good
  have k := h.powScratch
  have input : Block c.req c.frame (baseRegion t) := by rw [h.powSrc];exact (l.inputs (i := 0) (by decide)).1
  have exp : Block c.req c.frame (exponentRegion t) := by rw [h.powExp];exact l.accumulator.toBlock
  have out : Output c.req c.frame (resultRegion t) := by rw [h.powOut];exact l.temporary
  have last : ∀ p, (resultRegion t).Contains p → c.frame.area.Contains p := by
    rw [h.powOut];exact g.blocks.2.2.2.1
  have canon : residue (view t) (baseRegion t).base < modulus := by
    rw [h.powSrc]
    change residue (view t) c.req.z < modulus
    rw [v.input];exact encoded_canonical _
  have target := h.pc.trans c.power_target
  have shared (p : Address) (hit : (scratchRegion t).Contains p ∨ (resultRegion t).Contains p) :
      ¬(FrPow.ARM64.scope c.powBase t).shared p := by
    obtain ⟨inside,src,exp⟩ := h.powShared hit
    rintro (code|mul|pool|one|x|y)
    · exact table.codeAway p ⟨inside,code⟩
    · exact table.mulAway p ⟨inside,mul⟩
    · exact table.poolAway p ⟨inside,pool⟩
    · exact table.oneAway p ⟨inside,one⟩
    · exact src x
    · exact exp y
  exact ⟨{
    cpu := t
    ready := h.live
    pc := target
    code := table.code
    multiply := table.multiply
    stackAvailable := by rw [h.stack];exact Nat.le_trans (show 192 ≤ c.frame.child by change 192 ≤ 464;decide) g.low_room
    stackAligned := by apply beq_iff_eq.mpr;rw [h.stack];exact BatchInverse.ARM64.mask_of_aligned _ l.stack
    savedAligned := by
      rw [h.stack]
      apply BatchInverse.ARM64.mask_of_aligned
      have align := l.stack
      have space := g.low_room
      change 464 ≤ c.frame.low.toNat at space
      rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    returnAligned := by rw [h.ret];exact a.link_aligned _
    inputAligned := input.aligned
    exponentAligned := exp.aligned
    resultAligned := out.aligned
    codeValid := table.codeValid
    multiplyValid := table.multiplyValid
    constantsValid := table.constantsValid
    constantsAligned := table.constantsAligned
    oneValid := table.oneValid
    inputValid := input.valid
    exponentValid := exp.valid
    resultValid := out.valid
    stackShared := fun p hp => shared p (.inl hp)
    resultShared := fun p hp => shared p (.inr hp)
    stackResult := h.powDistinct
    readInput := fun q hq => a.read q (input.readable q hq)
    readExponent := fun q hq => a.read q (exp.readable q hq)
    readOne := table.readOne
    readConstants := table.readConstants
    readStack := fun q hq => a.read q (.inr (k.area g q hq))
    writeStack := fun q hq => a.write q (.inl (k.area g q hq))
    writeResult := fun q hq => a.write q (.inl (last q hq))
    canonical := canon
    oneValue := table.oneValue
    constantsValue := table.constantsValue
    inverseValue := table.inverseValue
  },rfl⟩

end Crypto.Kzg.Evaluate.ARM64
