import Proofs.P256PointLoad.X86Native
import Proofs.P256PointLoad.ARMField
import Proofs.P256ModMul.X86Frame

namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.X86_64.LocalReplay (Replay loaded checkFragment fragment_replay DataGrants)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd (Words addLimbs subLimbs selectLimbs selectLimbs_value subtractResidues subtractResidues_value)
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs wordAt)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

def fieldCode : FieldOp → List Instr
  | .mul => Crypto.P256.ModMul.X86_64.code
  | .add => Crypto.P256.ModAdd.X86_64.code
  | .sub => Crypto.P256.ModSub.X86_64.code

theorem field_checked (op : FieldOp) : checkFragment (Image.field op).bytes 0 (fieldCode op) = true := by
  cases op
  · exact Crypto.P256.ModMul.X86_64.image_checked
  · decide +kernel
  · decide +kernel

def fieldRead (s : Cpu) (r : GPR) : Words := readLimbs s.mem (s.regs.get r)

def fieldMemory (op : FieldOp) (s : Cpu) : Arm64.Memory :=
  let left := fieldRead s .rsi
  let right := fieldRead s .rdx
  match op with
  | .mul => byteView (pushedMemory s 6)
  | .add => writeLimbs (byteView s.mem) (s.regs.get .rdi) (addLimbs left right).1
  | .sub => writeLimbs (byteView s.mem) (s.regs.get .rdi) (subLimbs left right).1

def fieldRun (op : FieldOp) (s : Cpu) : Cpu := execute (fieldCode op) s

structure FieldEffect (op : FieldOp) (s out : Cpu) (words : Words) : Prop where
  memory : byteView out.mem = writeLimbs (fieldMemory op s) (s.regs.get .rdi) words
  value : words.value = fieldValue op (fieldRead s .rcx).value (fieldRead s .rsi).value (fieldRead s .rdx).value
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  input : out.regs.get .rbp = s.regs.get .rbp
  output : out.regs.get .rbx = s.regs.get .rbx
  constants : out.regs.get .r15 = s.regs.get .r15
  live : out.ms = none

structure LeafOperands (s : Cpu) : Prop where
  live : s.ms = none
  left : (fieldRead s .rsi).value < (fieldRead s .rcx).value
  right : (fieldRead s .rdx).value < (fieldRead s .rcx).value
  modulusSeparate : ∀ i : Fin 32, 32 ≤ (s.regs.get .rcx + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat
  returnSeparate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat
  returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

theorem add_field_effect (s : Cpu) (args : LeafOperands s) :
    ∃ words, FieldEffect .add s (fieldRun .add s) words := by
  obtain ⟨memory, live, pc, stack, saved⟩ :=
    Crypto.P256.ModAdd.X86_64.serial_effect s args.live args.modulusSeparate args.returnSeparate args.returns
  exact ⟨selectLimbs (fieldRead s .rsi) (fieldRead s .rdx) (fieldRead s .rcx),
    memory, selectLimbs_value _ _ _ args.left args.right, pc, stack,
    saved .rbp (by decide +kernel), saved .rbx (by decide +kernel), saved .r15 (by decide +kernel), live⟩

theorem sub_field_effect (s : Cpu) (args : LeafOperands s) :
    ∃ words, FieldEffect .sub s (fieldRun .sub s) words := by
  obtain ⟨memory, live, pc, stack, saved⟩ :=
    Crypto.P256.ModSub.X86_64.serial_effect s args.live args.modulusSeparate args.returnSeparate args.returns
  exact ⟨subtractResidues (fieldRead s .rsi) (fieldRead s .rdx) (fieldRead s .rcx),
    memory, subtractResidues_value _ _ _ args.left args.right, pc, stack,
    saved .rbp (by decide +kernel), saved .rbx (by decide +kernel), saved .r15 (by decide +kernel), live⟩

private theorem decode_limbs (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem field_read_limbs (m : Mem) (p : Val) :
    Crypto.P256.ModMul.X86_64.readLimbs m p = readLimbs m p := by
  simp only [Crypto.P256.ModMul.X86_64.readLimbs, readLimbs, byteView_read64]

structure MulFootprints (s : Cpu) : Prop where
  stack : (Crypto.P256.ModMul.X86_64.stackRegion s).Valid
  scratch : (Crypto.P256.ModMul.X86_64.scratchRegion s).Valid
  result : (Crypto.P256.ModMul.X86_64.resultRegion s).Valid
  left : (Crypto.P256.ModMul.X86_64.leftRegion s).Valid
  right : (Crypto.P256.ModMul.X86_64.rightRegion s).Valid
  table : (Crypto.P256.ModMul.X86_64.tableRegion s).Valid
  stackResult : (Crypto.P256.ModMul.X86_64.stackRegion s).Disjoint (Crypto.P256.ModMul.X86_64.resultRegion s)
  scratchLeft : (Crypto.P256.ModMul.X86_64.scratchRegion s).Disjoint (Crypto.P256.ModMul.X86_64.leftRegion s)
  scratchRight : (Crypto.P256.ModMul.X86_64.scratchRegion s).Disjoint (Crypto.P256.ModMul.X86_64.rightRegion s)
  scratchTable : (Crypto.P256.ModMul.X86_64.scratchRegion s).Disjoint (Crypto.P256.ModMul.X86_64.tableRegion s)

theorem mul_inputs (s : Cpu) (frame : MulFootprints s) (live : s.ms = none)
    (table : Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat)
    (right : (fieldRead s .rdx).value < (fieldRead s .rcx).value) :
    Crypto.P256.ModMul.X86_64.InputValues s := by
  obtain ⟨m, _, b, inverse⟩ := Crypto.P256.ModMul.X86_64.initial_values s
    frame.left frame.right frame.table frame.scratch frame.scratchLeft frame.scratchRight frame.scratchTable
  refine ⟨live, ?_, ?_⟩
  · rw [m, inverse]
    simpa only [fieldRead, field_read_limbs, Crypto.P256.ModMul.X86_64.tableRegion] using table
  · rw [b, m]
    simpa only [fieldRead, field_read_limbs, Crypto.P256.ModMul.X86_64.rightRegion,
      Crypto.P256.ModMul.X86_64.tableRegion] using right

theorem mul_field_effect (s : Cpu) (frame : MulFootprints s) (live : s.ms = none)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (table : Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat)
    (right : (fieldRead s .rdx).value < (fieldRead s .rcx).value) :
    ∃ words, FieldEffect .mul s (fieldRun .mul s) words := by
  obtain ⟨m, a, b, _⟩ := Crypto.P256.ModMul.X86_64.initial_values s
    frame.left frame.right frame.table frame.scratch frame.scratchLeft frame.scratchRight frame.scratchTable
  have inputs := mul_inputs s frame live table right
  obtain ⟨words, out⟩ := Crypto.P256.ModMul.X86_64.native_result_with_frame s inputs
    frame.stack frame.result frame.stackResult returns
  have enc := out.value
  rw [Crypto.P256.ModMul.referenceBytes, m, a, b, decode_limbs, decode_limbs, decode_limbs] at enc
  simp only [field_read_limbs, Crypto.P256.ModMul.X86_64.leftRegion, Crypto.P256.ModMul.X86_64.rightRegion,
    Crypto.P256.ModMul.X86_64.tableRegion] at enc
  let modulusValue := (fieldRead s .rcx).value
  let lhsValue := (fieldRead s .rsi).value
  let rhsValue := (fieldRead s .rdx).value
  let product : Int := (lhsValue : Int) * (rhsValue : Int) * Crypto.P256.ModMul.radix.gcdA modulusValue
  have positive : 0 < modulusValue := Nat.zero_lt_of_lt right
  have positiveInt : 0 < (modulusValue : Int) := by exact_mod_cast positive
  have productBound : Crypto.P256.ModMul.referenceValue modulusValue lhsValue rhsValue < modulusValue := by
    unfold Crypto.P256.ModMul.referenceValue
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg product (ne_of_gt positiveInt))]
    exact Int.emod_lt_of_pos product positiveInt
  have numeric := congrArg ofLE enc
  rw [decode_limbs, EthLib.Base.ByteOrder.ofLE_toLE] at numeric
  change words.value = Crypto.P256.ModMul.referenceValue modulusValue lhsValue rhsValue % 256 ^ 32 at numeric
  have bounded : Crypto.P256.ModMul.referenceValue modulusValue lhsValue rhsValue < 256 ^ 32 :=
    productBound.trans (fieldRead s .rcx).value_lt
  have atRbp := out.saved (1 : Fin 6)
  have atRbx := out.saved (0 : Fin 6)
  have atR15 := out.saved (5 : Fin 6)
  exact ⟨words, out.memory, numeric.trans (Nat.mod_eq_of_lt bounded), out.returns, out.stack,
    atRbp, atRbx, atR15, out.live⟩

def leafTrace (op : FieldOp) (s : Cpu) : List Crypto.X86_64.Event :=
  Crypto.X86_64.LocalReplay.observe (fieldCode op) s

theorem field_observed {origin : Val} {s : Cpu} {a : Authority} (op : FieldOp)
    (pc : s.rip = (Image.field op).address origin)
    (image : loaded (Image.field op).bytes ((Image.field op).address origin) s)
    (code : CodeAuthority (Image.field op).bytes ((Image.field op).address origin) a)
    (data : DataGrants a (fieldCode op) s) (live : (fieldRun op s).ms = none) :
    Crypto.X86_64.Linked.LinkedReplay (family origin) a s (leafTrace op s) (fieldRun op s) := by
  obtain ⟨events, path⟩ := fragment_replay (field_checked op) (by simpa using pc) image code data live
  unfold leafTrace
  rw [← path.observes]
  exact field_linked path

theorem field_replay {origin : Val} {s : Cpu} {a : Authority} (op : FieldOp)
    (pc : s.rip = (Image.field op).address origin)
    (image : loaded (Image.field op).bytes ((Image.field op).address origin) s)
    (code : CodeAuthority (Image.field op).bytes ((Image.field op).address origin) a)
    (data : DataGrants a (fieldCode op) s) (live : (fieldRun op s).ms = none) :
    ∃ events, Crypto.X86_64.Linked.LinkedReplay (family origin) a s events (fieldRun op s) :=
  ⟨_, field_observed op pc image code data live⟩

end Crypto.P256.PointLoad.X86_64
