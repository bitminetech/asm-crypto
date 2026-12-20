import Proofs.KzgVerifyKzgProof.RISCVPoint

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64

open Crypto.KzgValidateG1.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine RAMWindow ChunkCodePlacement)
open Crypto.BlsKeyValidatePoint.RISCV64 (ParserStaticImage SubgroupStaticImage CallerMemory
  callerInput callerOutput parserStatic subgroupStatic subgroup_static_independent code_across_cells)
open Crypto.BlsKeyValidate.RISCV64 (parser_static subgroup_static)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (CodeLoaded byteLength)
open Crypto.KzgValidateG1.Image (riscvInstructions riscvFetchSuffix)

structure PointSite (base : Addr) (s : CPU) : Prop where
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  literalValid : (literalArea base).Valid
  literal : (readWords s.mem (oneBase base)).bytes = Crypto.KzgValidateG1.nativeOne
  readLiteral : ∀ p, (literalArea base).Contains p → s.mem.canRead p 1 = true
  readInput : ∀ p, (callerInput s).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  writeOutput : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  wrapper : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base riscvInstructions
  wrapperSuffix : ∀ j (inside : j < riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + j))) = riscvFetchSuffix[j]
  placement : ChunkCodePlacement riscvInstructions base s.mem
  aligned : base.toNat % 8 = 0
  point : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (pointBase base) BlsKeyValidatePoint.Image.riscvInstructions
  pointSuffix : ∀ j (inside : j < BlsKeyValidatePoint.Image.riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (pointBase base + BitVec.ofNat 64
      (byteLength BlsKeyValidatePoint.Image.riscvInstructions + j))) = BlsKeyValidatePoint.Image.riscvFetchSuffix[j]
  pointPlace : ChunkCodePlacement BlsKeyValidatePoint.Image.riscvInstructions (pointBase base) s.mem
  parser : ParserStaticImage (pointBase base) s
  subgroup : SubgroupStaticImage (pointBase base) (pointPlacement s)
  separated : ∀ p, (scopeAt base s).exclusive p → (scopeAt base s).shared p → False
  ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1
  link : (s.reg 1#5).toNat % 2 = 0

end Crypto.Kzg.VerifyKzgProof.RISCV64

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages


open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


theorem Launched.point_resources (p : Entry l v base a)
    (h : Launched l v base a s c) (q : c.point) (g : PointSite (base + BitVec.ofInt 64 (delta c)) s) :
    KzgValidateG1.RISCV64.Resources (base + BitVec.ofInt 64 (delta c)) s := by
  have worker := p.inputs.valid.worker h.step.room
  exact {
    room := h.point_room p
    stackAlign := g.stackAlign
    inputAlign := by rw [h.point_input q];exact p.inputs.valid.aligned _
    outputAlign := by rw [h.point_output q,VerifyImpl.Layout.at_slot];exact worker.aligned _
    inputValid := by rw [h.point_input q];exact p.inputs.valid.input _
    outputValid := by rw [h.point_output q];exact worker.slot _
    stackOutput := h.point_away p q
    literalValid := g.literalValid
    literal := g.literal
    readLiteral := g.readLiteral
    readInput := g.readInput
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    wrapper := g.wrapper
    wrapperSuffix := g.wrapperSuffix
    placement := g.placement
    aligned := g.aligned
    point := g.point
    pointSuffix := g.pointSuffix
    pointPlace := g.pointPlace
    parser := g.parser
    subgroup := g.subgroup
    separated := g.separated
    ram := g.ram
    link := g.link
  }

#print axioms Launched.point_resources

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
