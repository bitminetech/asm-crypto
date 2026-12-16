import Proofs.KzgEvaluate.X86PowerGeometry
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.X86_64 (inputArea exponentInput outputArea totalStack)
open Crypto.Kzg.FrPow.X86_64 (Invocation)
open Crypto.Kzg.FrInverse (encoded_canonical)
open Crypto.Kzg.FrSub (modulus)

theorem Launch.powInvocation (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x) :
    ∃ z : Invocation c.powBase, z.cpu = t ∧ z.authority = c.auth := by
  have a := h.active.ready
  have l := a.layout
  have table := a.tables
  have g := l.good
  have k := h.powScratch
  have input : Block c.req c.frame (inputArea t) := by rw [h.powSrc];exact (l.inputs (i := 0) (by decide)).1
  have exp : Block c.req c.frame (exponentInput t) := by rw [h.powExp];exact l.accumulator.toBlock
  have out : Output c.req c.frame (outputArea t) := by rw [h.powOut];exact l.temporary
  have last : ∀ p, (outputArea t).Contains p → c.frame.area.Contains p := by
    rw [h.powOut];exact g.blocks.2.2.2.1
  have canon : residue (view t) (inputArea t).base < modulus := by
    rw [h.powSrc]
    change residue (view t) c.req.z < modulus
    rw [v.input];exact encoded_canonical _
  have target := h.pc.trans c.power_target
  have ret : Scratch c.frame (FrPow.X86_64.linkedReturn t) := by
    rw [FrPow.X86_64.linkedReturn,h.stack]
    exact Scratch.link g (by change 8 ≤ 400;decide)
  have apart : (totalStack t).Disjoint (FrPow.X86_64.linkedReturn t) := by
    rw [totalStack,FrPow.X86_64.linkedReturn,h.stack]
    exact Scratch.split g (by change 200+8 ≤ 400;decide)
  have disj : (outputArea t).Disjoint (FrPow.X86_64.linkedReturn t) :=
    fun p hp => out.above p ⟨hp.1,ret.inside p hp.2⟩
  have separate (p : Address) (hit : (FrPow.X86_64.scope c.powBase t).exclusive p) :
      ¬(FrPow.X86_64.scope c.powBase t).shared p := by
    obtain ⟨inside,src,ex⟩ := h.powShared hit
    rintro (⟨w,code⟩|mul|link|one|e|pool|i)
    · exact table.codeAway w p ⟨inside,code⟩
    · exact table.mulAway p ⟨inside,mul⟩
    · exact hit.elim (fun z => apart p ⟨z,link⟩) (fun z => disj p ⟨z,link⟩)
    · exact table.oneAway p ⟨inside,one⟩
    · exact ex e
    · exact table.poolAway p ⟨inside,pool⟩
    · exact src i
  exact ⟨{
    cpu := t
    authority := c.auth
    pc := target
    live := h.live
    code := table.code
    codeExtent := table.codeExtent
    codeAccess := table.codeAccess
    product := table.product
    productExtent := table.productExtent
    productAccess := table.productAccess
    stackAvailable := by
      rw [h.stack]
      have room := g.low_room
      change 400 ≤ c.frame.low.toNat at room
      rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    stackAligned := by rw [h.stack];exact l.link_aligned
    stackRead := fun q hq => a.read q (.inr (k.area g q hq))
    stackWrite := fun q hq => a.write q (.inl (k.area g q hq))
    returnExtent := ret.valid
    returnRead := fun q hq => a.read q (.inr (ret.area g q hq))
    returnTarget := by rw [h.ret];exact h.start.resume _
    returnSeparate := apart
    outputReturn := disj
    inputExtent := input.valid
    inputRead := fun q hq => a.read q (input.readable q hq)
    outputExtent := out.valid
    outputWrite := fun q hq => a.write q (.inl (last q hq))
    stackInput := fun p hp => input.above p ⟨hp.2,k.inside p hp.1⟩
    stackOutput := h.powDistinct
    oneExtent := table.oneExtent
    oneRead := table.oneRead
    oneMatch := table.oneMatch
    stackOne := disjoint_part table.oneAway (k.area g)
    expExtent := exp.valid
    expRead := fun q hq => a.read q (exp.readable q hq)
    stackExp := fun p hp => exp.above p ⟨hp.2,k.inside p hp.1⟩
    poolExtent := table.poolExtent
    poolRead := table.poolRead
    modulusMatches := table.modulusMatches
    inverseMatches := table.inverseMatches
    stackPool := disjoint_part table.poolAway (k.area g)
    canonicalInput := canon
    partition := separate
  },rfl,rfl⟩

end Crypto.Kzg.Evaluate.X86_64
