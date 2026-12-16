import Proofs.KzgComputeChallenge.RISCVValidateSpace

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

namespace Crypto.KzgValidateG1.RISCV64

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

structure ComputeChallengeImage (base : Addr) (s : CPU) : Prop where
  literalValid : (literalArea base).Valid
  literal : (readWords s.mem (oneBase base)).bytes = nativeOne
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

end Crypto.KzgValidateG1.RISCV64

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s u : CPU} {n : Nat}

open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard)

variable {c : Invocation rom base s n}

structure ValidationLoad (c : Invocation rom base s n) : Prop where
  covered : CoversValidate rom base
  image : ∀ u, SameImage rom base s u →
    Crypto.KzgValidateG1.RISCV64.ComputeChallengeImage (validateBase base) u

variable (load : ValidationLoad c) (h : AtCall c u) (args : ValidateArgs base s u n)
include load h args

theorem validation_resources (env : Environment rom base s n) :
    Crypto.KzgValidateG1.RISCV64.Resources (validateBase base) u := by
  have image := load.image u h.fixed
  have route := args.delegate h load.covered
  refine {
    link := h.link
    ram := fun p hit => env.ram p (route.protects p hit)
    readLiteral := fun p hit => h.read p (route.protects p (.inl (.inl (.inr hit))))
    readInput := fun p hit => h.read p (.inl (args.key_shared h p hit))
    readStack := fun p hit => h.read p (.inr (route.exclusive p (.inl hit)))
    writeStack := fun p hit => h.write p (route.exclusive p (.inl hit))
    writeOutput := fun p hit => h.write p (route.exclusive p (.inr hit))
    room := h.room
    stackAlign := h.align
    inputAlign := by rw [args.input_area]; exact c.mapping.commitmentAlignment
    outputAlign := by rw [args.output_area]; exact h.ready.point_aligned
    inputValid := by rw [args.input_area]; exact c.mapping.commitmentValid
    outputValid := by rw [args.output_area]; exact h.ready.point_valid
    stackOutput := args.stack_point h
    separated := args.apart h load.covered
    literalValid := image.literalValid
    literal := image.literal
    wrapper := image.wrapper
    wrapperSuffix := image.wrapperSuffix
    placement := image.placement
    aligned := image.aligned
    point := image.point
    pointSuffix := image.pointSuffix
    pointPlace := image.pointPlace
    parser := image.parser
    subgroup := image.subgroup
  }

def validationCall (env : Environment rom base s n)
    (m : Machine) (board : ScalarBoard m) (initial : StateAgrees m u) :
    Crypto.KzgValidateG1.RISCV64.Call (validateBase base) :=
  ⟨u,m,args.pc,validation_resources load h args env,board,initial⟩

#print axioms validation_resources
end Crypto.Kzg.ComputeChallenge.RISCV64
