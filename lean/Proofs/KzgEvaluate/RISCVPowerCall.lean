import Proofs.KzgEvaluate.RISCVPowerGeometry
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.RISCV64 (sourceArea exponentInput resultArea totalStack)
open Crypto.Kzg.FrPow.RISCV64 (Invocation)
open Crypto.Kzg.FrInverse (encoded_canonical)
open Crypto.Kzg.FrSub (modulus)

theorem Launch.powInvocation (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x) :
    ∃ z : Invocation c.powBase, z.cpu = t := by
  have a := h.active.ready
  have l := a.layout
  have table := a.tables
  have g := l.good
  have k := h.powScratch
  have input : Block c.req c.frame (sourceArea t) := by rw [h.powSrc];exact (l.inputs (i := 0) (by decide)).1
  have exp : Block c.req c.frame (exponentInput t) := by rw [h.powExp];exact l.accumulator.toBlock
  have out : Output c.req c.frame (resultArea t) := by rw [h.powOut];exact l.temporary
  have last : ∀ p, (resultArea t).Contains p → c.frame.area.Contains p := by
    rw [h.powOut];exact g.blocks.2.2.2.1
  have canon : residue (view t) (sourceArea t).base < modulus := by
    rw [h.powSrc]
    change residue (view t) c.req.z < modulus
    rw [v.input];exact encoded_canonical _
  have target := h.pc.trans c.power_target
  exact ⟨{
    cpu := t
    pc := target
    code := table.code
    codeValid := table.codeValid
    exec := table.exec
    codeAlignment := table.codeAlignment
    stackAvailable := by rw [h.stack];exact Nat.le_trans (show 288 ≤ c.frame.child by change 288 ≤ 592;decide) g.low_room
    stackAligned := by rw [h.stack];exact l.stack
    returnAligned := by rw [h.ret];exact a.link_aligned _
    sourceExtent := input.valid
    resultExtent := out.valid
    sourceAligned := input.aligned
    resultAligned := out.aligned
    sourceRead := fun q hq => a.read q (input.readable q hq)
    resultWrite := fun q hq => a.write q (.inl (last q hq))
    stackRead := fun q hq => a.read q (.inr (k.area g q hq))
    stackWrite := fun q hq => a.write q (.inl (k.area g q hq))
    stackSource := fun p hp => input.above p ⟨hp.2,k.inside p hp.1⟩
    stackResult := h.powDistinct
    exponentExtent := exp.valid
    exponentAligned := exp.aligned
    exponentRead := fun q hq => a.read q (exp.readable q hq)
    stackExponent := fun p hp => exp.above p ⟨hp.2,k.inside p hp.1⟩
    oneExtent := table.oneExtent
    oneAligned := table.oneAligned
    oneRead := table.oneRead
    oneMatch := table.oneMatch
    stackOne := disjoint_part table.oneAway (k.area g)
    poolExtent := table.poolExtent
    poolAligned := table.poolAligned
    poolRead := table.poolRead
    modulusMatch := table.modulusMatch
    inverseMatch := table.inverseMatch
    stackPool := disjoint_part table.poolAway (k.area g)
    canonical := canon
    sourceResult := fun p hp => (h.powShared (.inr hp.2)).2.1 hp.1
    exponentResult := fun p hp => (h.powShared (.inr hp.2)).2.2 hp.1
    stackCode := fun w => disjoint_part (table.codeAway w) (k.area g)
    resultCode := fun w => disjoint_part (table.codeAway w) last
    resultOne := disjoint_part table.oneAway last
    resultPool := disjoint_part table.poolAway last
  },rfl⟩

end Crypto.Kzg.Evaluate.RISCV64
