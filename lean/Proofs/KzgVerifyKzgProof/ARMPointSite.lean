import Proofs.KzgVerifyKzgProof.ARMPoint

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64

open Crypto.KzgValidateG1.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes words_of_same_cells word_of_same_cells)
open Crypto.BlsKeyValidatePoint.ARM64 (ParserResources SubgroupStatic ImmutablePool SerialResources
  parserBase subgroupBase parserInput outputPoint DoublePool AddPool OnePool ProductPool SumPool
  codeFootprint)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

structure PointParserSite (base : Crypto.Baseline.Address) (s : State) : Prop where
  alignedStack : s.spAligned = true
  alignedEntry : (parserBase base).toNat % 4 = 0
  alignedLink : (base + 48#64).toNat % 4 = 0
  codeValid : ∀ i, (BlsG1Uncompress.ARM64.codeArea (parserBase base) i).Valid
  literalValid : ∀ k, (BlsG1Uncompress.ARM64.literalArea (parserBase base) k).Valid
  literalAligned : ∀ k, (BlsG1Uncompress.ARM64.literalArea (parserBase base) k).base.toNat % 8 = 0
  loaded : ∀ i, (BlsKeyValidatePoint.ARM64.imageAt base (.parser i)).CodeLoaded s.mem
  stackCode : ∀ i, (BlsKeyValidatePoint.ARM64.stack s).Disjoint (BlsG1Uncompress.ARM64.codeArea (parserBase base) i)
  stackLiteral : ∀ k, (BlsKeyValidatePoint.ARM64.stack s).Disjoint (BlsG1Uncompress.ARM64.literalArea (parserBase base) k)
  inputRead : ∀ p, (parserInput s).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (BlsKeyValidatePoint.ARM64.stack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (BlsKeyValidatePoint.ARM64.stack s).Contains p → s.mem.canWrite p 1 = true
  literalRead : ∀ k p, (BlsG1Uncompress.ARM64.literalArea (parserBase base) k).Contains p →
    s.mem.canRead p 1 = true
  literals : BlsG1Uncompress.ARM64.ImageLiterals (parserBase base) s.mem

structure PointSite (base : Crypto.Baseline.Address) (s : State) : Prop where
  outerImage : (KzgValidateG1.ARM64.imageAt base (.inl ())).CodeLoaded s.mem
  pointImage : (BlsKeyValidatePoint.ARM64.imageAt (pointBase base) .wrapper).CodeLoaded s.mem
  entryAligned : base.toNat % 4 = 0
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  stackSeparate : ∀ p, (stack s).Contains p → ¬ (scopeAt base s).shared p
  stackRead : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true
  outputShared : ∀ p, (output s).Contains p → ¬ (scopeAt base s).shared p
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  parser : PointParserSite (pointBase base) s
  subgroup : SubgroupStatic (pointBase base) s

end Crypto.Kzg.VerifyKzgProof.ARM64

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages


open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


theorem Launched.point_resources (p : Entry l v base a)
    (h : Launched l v base fast a s c) (q : c.point) (g : PointSite (base + BitVec.ofInt 64 (delta c)) s) :
    KzgValidateG1.ARM64.Resources (base + BitVec.ofInt 64 (delta c)) s := by
  have worker := p.inputs.valid.worker h.step.room

  have away : (BlsKeyValidatePoint.ARM64.stack s).Disjoint (BlsG1Uncompress.ARM64.input s) := by
    rw [h.point_input q]
    have st : BlsKeyValidatePoint.ARM64.stack s = Crypto.HMACSHA256.stackRegion (stack a).child 2640 := by
      unfold BlsKeyValidatePoint.ARM64.stack
      rw [h.sp]
      rfl
    rw [st]
    exact fun x hit => p.inputs.inputs c.source x
      ⟨Stack.child_in p.inputs.room (by change 2640 ≤ 3952;decide) x hit.1,hit.2⟩
  exact {
    pc := h.pc
    live := h.live
    outerImage := g.outerImage
    pointImage := g.pointImage
    entryAligned := g.entryAligned
    linkAligned := g.linkAligned
    stackSpace := h.point_room p
    stackSeparate := g.stackSeparate
    stackRead := g.stackRead
    stackWrite := g.stackWrite
    outputValid := by rw [h.point_output q];exact worker.slot _
    outputAligned := by rw [h.point_output q,VerifyImpl.Layout.at_slot];exact worker.aligned _
    outputSeparate := fun x hit hbad => hbad.elim (g.outputShared x hit) (fun st => h.point_away p q x ⟨st,hit⟩)
    outputWrite := g.outputWrite
    parser := {
      stackAvailable := Nat.le_trans (by decide : 2640 ≤ 2736) (h.point_room p)
      alignedStack := g.parser.alignedStack
      alignedEntry := g.parser.alignedEntry
      alignedLink := g.parser.alignedLink
      alignedInput := by unfold BlsKeyValidatePoint.ARM64.parserInput; rw [h.point_input q];exact p.inputs.valid.aligned _
      inputValid := by unfold BlsKeyValidatePoint.ARM64.parserInput; rw [h.point_input q];exact p.inputs.valid.input _
      codeValid := g.parser.codeValid
      literalValid := g.parser.literalValid
      literalAligned := g.parser.literalAligned
      loaded := g.parser.loaded
      stackInput := away
      stackCode := g.parser.stackCode
      stackLiteral := g.parser.stackLiteral
      inputRead := g.parser.inputRead
      stackRead := g.parser.stackRead
      stackWrite := g.parser.stackWrite
      literalRead := g.parser.literalRead
      literals := g.parser.literals
    }
    subgroup := g.subgroup
  }

#print axioms Launched.point_resources

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
