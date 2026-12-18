import Proofs.BlsSimpleSwu.X86Path

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Mul (fromFp reduced)
open EthLib.Cryptography.Bls (Fp)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (Words modulusWords modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsG2Uncompress.X86_64 (CallArgs Preserved Frozen)
open Crypto.BlsFpAdd.X86_64 (Grants Boundary constantAddr SameAddress inputAddr rightAddr resultAddr stackAddr)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure ScalarReady (base : Val) (a s : Cpu) : Prop extends
    LocalState base a s CallSite.plusOne.start where
  canonical : reduced (value a s (.work 7))

structure ScalarRoom (base : Val) (ra : Authority) (a : Cpu) : Prop where
  image : loaded BlsFpAdd.x86Instructions base a
  codeValid : (Region.mk base (byteLength BlsFpAdd.x86Instructions)).Valid
  frozen : Frozen ra (Region.mk base (byteLength BlsFpAdd.x86Instructions))
  grants : Grants base ra 0 a
  constant : memoryWords a (constantAddr a) = modulusWords
  one : (memoryWords a (a.regs.get .rdx)).value = fromFp Fp.one
  tableValid : (Region.mk (constantAddr a) 48).Valid
  tableFixed : Frozen ra (Region.mk (constantAddr a) 48)
  oneValid : (Region.mk (a.regs.get .rdx) 48).Valid
  oneFixed : Frozen ra (Region.mk (a.regs.get .rdx) 48)
  constantApart : ∀ i : Fin 48, 48 ≤ (constantAddr a + BitVec.ofNat 64 i.val - a.regs.get .rdi).toNat
  returnApart : ∀ i : Fin 8, 48 ≤ (a.regs.get .rsp + BitVec.ofNat 64 i.val - a.regs.get .rdi).toNat
  stackAligned : (a.regs.get .rsp).toNat % 16 = 8
  oneAligned : (a.regs.get .rdx).toNat % 8 = 0
  outputAligned : (a.regs.get .rdi).toNat % 8 = 0

theorem AtChild.scalar_dst (h : AtChild fast base .plusOne a s t) :
    t.regs.get .rdi = (Operand.work 7).addr (layout a) := by
  simp only [h.step.first,CallSite.first,h.before.stack]; rfl

theorem AtChild.scalar_src (h : AtChild fast base .plusOne a s t) :
    t.regs.get .rsi = (Operand.work 7).addr (layout a) := by
  simp only [h.step.second,CallSite.second,h.before.stack]; rfl

theorem AtChild.scalar_one (h : AtChild fast base .plusOne a s t) :
    t.regs.get .rdx = base + BitVec.ofNat 64 (oneDelta fast) := by
  simp only [h.step.third,CallSite.third,h.before.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  cases fast <;> rfl

theorem AtChild.scalar_public (h : AtChild fast base .plusOne a s u)
    (k : AtChild fast base .plusOne b t v) (same : SamePublic a b) : SameAddress u v 0 := by
  refine ⟨h.step.pc.trans k.step.pc.symm,fun _ => ⟨?_,?_⟩,?_,?_⟩
  · rw [inputAddr,inputAddr,h.scalar_src,k.scalar_src,same.layout_eq]
  · rw [rightAddr,rightAddr,h.scalar_one,k.scalar_one]
  · rw [resultAddr,resultAddr,h.scalar_dst,k.scalar_dst,same.layout_eq]
  · rw [stackAddr,stackAddr,h.stack,k.stack,same.work]

structure ScalarInput (base : Val) (ra : Authority) (t : Cpu) : Prop where
  image : loaded BlsFpAdd.x86Instructions base t
  grants : Grants base ra 0 t
  boundary : Boundary t
  one : (memoryWords t (t.regs.get .rdx)).value = fromFp Fp.one

theorem ScalarRoom.enter (r : ScalarRoom base ra a) (h : CallArgs a t)
    (third : t.regs.get .rdx = a.regs.get .rdx) (st : Preserved ra a t)
    (link : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (valid : (memoryWords t (t.regs.get .rsi)).value < modulus) : ScalarInput base ra t := by
  have one : (memoryWords t (t.regs.get .rdx)).value = fromFp Fp.one := by
    rw [third]
    exact (congrArg Words.value (st.limbs _ r.oneValid r.oneFixed (Nat.le_refl 48))).trans r.one
  have c : constantAddr t = constantAddr a := by rw [constantAddr,constantAddr,h.pc]
  refine ⟨st.code r.codeValid r.frozen r.image,?_,⟨valid,?_,?_,?_,?_,link⟩,one⟩
  · refine ⟨r.grants.code, ?_, ?_, r.grants.constants, ?_, ?_, ?_⟩
    · simp only [inputAddr,h.second]; exact r.grants.readInput
    · simp only [rightAddr,third]; exact r.grants.readRight
    · simp only [resultAddr,h.first]; exact r.grants.writes
    · simp only [resultAddr,h.first]; exact r.grants.readSaved
    · simp only [stackAddr,h.sp]; exact r.grants.readLink
  · rw [one]; exact Fp.one.lt
  · rw [c]; exact (st.limbs _ r.tableValid r.tableFixed (Nat.le_refl 48)).trans r.constant
  · rw [c,h.first]; exact r.constantApart
  · rw [h.sp,h.first]; exact r.returnApart

theorem Invoke.scalar_input (h : Invoke fast base .plusOne ra a s ev t)
    (r : ScalarRoom (CallSite.plusOne.target fast base) ra (slots fast base .plusOne a))
    (g : Geometry a) (p : ScalarReady base a s) :
    ScalarInput (CallSite.plusOne.target fast base) ra t := by
  apply r.enter h.child.args (h.child.third_slot (by simp)) h.kept h.link
  change (BlsFpMul.X86_64.readLimbs t.mem (t.regs.get .rsi)).value < modulus
  rw [BlsG2Uncompress.X86_64.native_limbs,h.child.scalar_src]
  change (readFp2 (byteView t.mem) ((Operand.work 7).addr (layout a))).values.1 < modulus
  rw [h.child.read g]
  exact p.canonical.1

#print axioms AtChild.scalar_dst
#print axioms AtChild.scalar_src
#print axioms AtChild.scalar_one
#print axioms AtChild.scalar_public
#print axioms ScalarRoom.enter
#print axioms Invoke.scalar_input

end Crypto.BlsSimpleSwu.X86_64
