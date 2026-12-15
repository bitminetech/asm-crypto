import Proofs.Ed25519ScalarMul.X86Path
import Proofs.Ed25519ScalarMul.X86Frame
import Proofs.Secp256k1PointAffine.X86CallEntry
import Proofs.P256PointLoad.X86FieldEffect

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.LocalReplay (Replay loaded DataGrants fragment_replay observe)
open PointAffineImage.X86_64 (instructions)
open Crypto.P256.PointLoad.X86_64 (fieldRead MulFootprints mul_inputs fieldMemory)
open Crypto.Ed25519.ScalarMul.X86_64 (code reordered image_checked successFrame write_eq run_append returnCode)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs)
open Crypto.X86_64 (byteView byteView_read64)
open EthLib.Base.ByteOrder (toLE ofLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

structure Normalized (base : Val) (i : ProductIndex) (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i))
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (linkOffset i)
  output : t.regs.get .rdi = slotAddress s (product i).output
  left : t.regs.get .rsi = slotAddress s (product i).left
  right : t.regs.get .rdx = slotAddress s (product i).right
  modulus : t.regs.get .rcx = s.regs.get .r15
  parentModulus : t.regs.get .r15 = s.regs.get .r15
  parentOutput : t.regs.get .rbx = s.regs.get .rbx
  parentInput : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

theorem Entered.normalized {base} {i} {s t : Cpu} (e : Entered base i s t) :
    Normalized base i s (reordered t) := by
  exact ⟨e.stack, e.memory, e.link, e.output, e.left, e.right, e.modulus, e.parentModulus, e.parentOutput, e.parentInput, e.live, e.r12, e.r13, e.r14⟩

structure ProductEffect (s t : Cpu) (words : Words) : Prop where
  memory : byteView t.mem = writeLimbs (fieldMemory .mul s) (s.regs.get .rdi) words
  value : words.value = Crypto.P256.ModMul.referenceValue (fieldRead s .rcx).value (fieldRead s .rsi).value (fieldRead s .rdx).value
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  constants : t.regs.get .r15 = s.regs.get .r15
  live : t.ms = none
  status : t.regs.get .rax = 0
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

private theorem decode_limbs (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem field_read_limbs (m : Mem) (p : Val) :
    Crypto.P256.ModMul.X86_64.readLimbs m p = readLimbs m p := by
  simp only [Crypto.P256.ModMul.X86_64.readLimbs, readLimbs, byteView_read64]

private theorem multiply_effect (cpu : Cpu) (s : Cpu) (hs : s = reordered cpu) (frame : MulFootprints s) (live : s.ms = none)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (table : Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat)
    (right : (fieldRead s .rdx).value < (fieldRead s .rcx).value) :
    ∃ words, ProductEffect s (execute code cpu) words := by
  subst s
  let s := reordered cpu
  obtain ⟨m, a, b, _⟩ := Crypto.P256.ModMul.X86_64.initial_values s
    frame.left frame.right frame.table frame.scratch frame.scratchLeft frame.scratchRight frame.scratchTable
  have inputs := mul_inputs s frame live table right
  let written := Crypto.P256.ModMul.X86_64.writtenState s
  let cleared := X86.step returnCode written
  obtain ⟨words, mem, stack, running, expected⟩ := Crypto.P256.ModMul.X86_64.computed_output s inputs
  obtain ⟨newMem, newStack, newLive, status⟩ := successFrame written running
  have final := Crypto.P256.ModMul.X86_64.native_result_from_written s cleared words
    frame.stack frame.result frame.stackResult returns (newMem.trans mem) (newStack.trans stack) newLive expected
  have run : execute code cpu = execute Crypto.P256.ModMul.X86_64.restore cleared := by
    unfold code
    rw [run_append, run_append, write_eq cpu live]
    rfl
  rw [run]
  have out := final.1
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
    atRbp, atRbx, atR15, out.live, final.2.trans status, out.saved 2, out.saved 3, out.saved 4⟩

abbrev fieldImage := Crypto.Ed25519.ScalarMulImage.X86_64.instructions

structure MultiplyInputs (s : Cpu) : Prop where
  footprint : MulFootprints s
  right : (fieldRead s .rdx).value < (fieldRead s .rcx).value
  modulus : Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value
    (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat

def performed (i : ProductIndex) (s : Cpu) : Cpu := execute code (entered i s)

/-- Bind the branch to its real fetched bytes, establish where it enters,
    and replay the checked x86-64 arithmetic leaf at that address. -/
theorem linked_field_call {base : Val} {s : Cpu} {authority : Authority} (i : ProductIndex)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (live : s.ms = none)
    (canonicalEntry : canonical (base + BitVec.ofNat 64 multiplyOffset) = true)
    (returnCanonical : canonical (base + BitVec.ofNat 64 (linkOffset i)) = true)
    (parent : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (child : loaded fieldImage (base + BitVec.ofNat 64 multiplyOffset) (entered i s))
    (childExec : CodeAuthority fieldImage (base + BitVec.ofNat 64 multiplyOffset) authority)
    (grants : DataGrants authority code (entered i s))
    (inputs : MultiplyInputs (reordered (entered i s))) :
    Crypto.X86_64.FieldReplay.fetch Crypto.P256.PointLoad.X86_64.decodeChunk instructions base
      (execute (arguments (product i)) s) = some (jump i) ∧
    ∃ events words,
      Replay fieldImage (base + BitVec.ofNat 64 multiplyOffset)
        authority (entered i s) code events (performed i s) ∧
      ProductEffect (reordered (entered i s)) (performed i s) words ∧
      (performed i s).rip = base + BitVec.ofNat 64 (linkOffset i) := by
  let args := execute (arguments (product i)) s
  have prep : Prepared (product i) s args := prepare _ _ live
  have branchPC : args.rip = base + BitVec.ofNat 64 (callOffset i) := by
    rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    have advance : ∀ j : ProductIndex,
        argumentOffset j + (((arguments (product j)).map Instr.len).sum) = callOffset j := by decide +kernel
    rw [advance]
  have parentArgs : Crypto.X86_64.FieldReplay.loaded instructions base args := by
    intro offset inside
    have byte := parent offset inside
    change UInt8.ofBitVec (args.mem.read _) = _
    rw [prep.memory]
    exact byte
  refine ⟨jump_fetch i branchPC parentArgs, ?_⟩
  have effect := entered_effect base i s live site canonicalEntry
  have returns : canonical ((entered i s).mem.readSize .q ((entered i s).regs.get .rsp)) = true := by
    rw [effect.link]
    exact returnCanonical
  obtain ⟨words, result⟩ := multiply_effect (entered i s) _ rfl inputs.footprint effect.live returns inputs.modulus inputs.right
  have childPC : (entered i s).rip =
      base + BitVec.ofNat 64 multiplyOffset + BitVec.ofNat 64 0 := by
    simp only [effect.pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨events, execution⟩ := fragment_replay image_checked childPC child childExec grants result.live
  exact ⟨events, words, execution, result, result.pc.trans effect.link⟩

end Crypto.Secp256k1.PointAffine.X86_64
