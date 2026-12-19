import Proofs.BlsCoreVerify.RISCVKeyPatch
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)


open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsKeyValidatePoint.RISCV64 (scopeAt fullStack callerInput callerOutput)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point (savedAt)
variable {sc : BorrowScope} {ctx : Ambient sc} {i : Nat} {m n : Machine} {x y u v : CPU}
  {e : Trace} {log : Log} {top : Addr} {c : Context} {g : Grant l.hash c top}

open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsKeyValidatePoint.Image (riscvFetchSuffix)
open Crypto.BlsKeyValidatePoint.RISCV64 (ParserStaticImage SubgroupStaticImage Resources)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

/-- Placement and access rights for the linked validation routine. -/
structure ValidationImage (addr : Addr) (sc : BorrowScope) (s : CPU) : Prop where
  wrapper : Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) addr Crypto.BlsKeyValidatePoint.Image.riscvInstructions
  suffix : ∀ j (inside : j < riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (addr + BitVec.ofNat 64 (Crypto.Keccak256.byteLength Crypto.BlsKeyValidatePoint.Image.riscvInstructions + j))) =
      riscvFetchSuffix[j]
  placement : ChunkCodePlacement Crypto.BlsKeyValidatePoint.Image.riscvInstructions addr s.mem
  aligned : addr.toNat % 8 = 0
  parser : ParserStaticImage addr s
  subgroup : SubgroupStaticImage addr s
  separated : ∀ p, (scopeAt addr s).exclusive p → (scopeAt addr s).shared p → False
  included : Included (scopeAt addr s) sc
  readInput : ∀ p, (callerInput s).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  writeOutput : ∀ p, (callerOutput s).Contains p → s.mem.canWrite p 1 = true
  link : (s.reg 1#5).toNat % 2 = 0

structure AtKey (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
  arrived : Arrived l msg base a s .validate
  checked : Checked l (wire l (memory a)) (memory s)

theorem AtKey.inputs (h : AtKey l msg base a s) (z : BorrowAgreement sc.protected s x) :
    x.pc = keyBase base ∧ x.reg 2#5 = (stack a).child ∧ x.reg 10#5 = l.point ∧
    x.reg 11#5 = l.q ∧ x.reg 1#5 = base + 80#64 := by
  have r := h.arrived.landing
  have eq (j : Crypto.RISCV64.Reg) : x.reg j = s.reg j := by simp only [CPU.reg,z.registers]
  exact ⟨z.pc.symm.trans r.pc,(eq _).trans r.sp,(eq _).trans r.actual.1,(eq _).trans r.actual.2,(eq _).trans r.link⟩

theorem AtKey.input_key (p : Entry l msg dst base a) (h : AtKey l msg base a s)
    (z : BorrowAgreement sc.protected s x) (img : ValidationImage (keyBase base) sc x) :
    callerBytes x = publicKey l (memory a) := by
  refine Eq.trans ?_ (h.arrived.key_bytes p)
  have reg := (h.inputs z).2.2.1
  have valid : (callerInput x).Valid := by rw [callerInput,reg];exact p.inputs.space.layout.key
  apply Vector.ext
  intro j hj
  simp only [callerBytes,BlsG1Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  rw [h.arrived.landing.actual.1,← reg]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (z.memory _ (img.included.protectedAt _
    (.inl (.inr (.inr (.inr (caller_region_contains_offset _ valid j hj))))))).symm)

theorem AtKey.resources (p : Entry l msg dst base a) (h : AtKey l msg base a s)
    (aligned : (a.reg 2#5).toNat % 16 = 0) (ctx : Ambient sc)
    (z : BorrowAgreement sc.protected s x) (img : ValidationImage (keyBase base) sc x) :
    Resources (keyBase base) x := by
  obtain ⟨_,sp,src,out,_⟩ := h.inputs z
  have v := p.inputs.space
  have cap : 2768 ≤ (stack a).depth := by change 2768 ≤ 3952;decide
  have st : fullStack x = stackRegion (stack a).child 2768 := by rw [fullStack,sp];rfl
  have r : callerInput x = l.key := by rw [callerInput,src];rfl
  have d : callerOutput x = stagedKey l := by rw [callerOutput,out];rfl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,img.readInput,img.readStack,img.writeStack,img.writeOutput⟩,
    img.wrapper,img.suffix,img.placement,img.aligned,img.parser,img.subgroup,img.separated,
    fun ptr hit => ctx.ram ptr (img.included.protectedAt ptr hit),img.link⟩
  · rw [sp]
    exact cap.trans (Stack.available v.room)
  · rw [sp]
    have room : 4080 ≤ (a.reg 2#5).toNat := v.room
    change (a.reg 2#5 - 128#64 - 0#64).toNat % 16 = 0
    rw [BitVec.sub_zero,BitVec.toNat_sub_of_le (by change 128 ≤ (a.reg 2#5).toNat;omega)]
    change ((a.reg 2#5).toNat - 128) % 16 = 0
    omega
  · rw [src];exact v.layout.keyAligned
  · rw [out];exact Crypto.BlsMillerLoop.aligned_plus v.layout.workAligned (n := 584) (by decide)
  · rw [r];exact v.layout.key
  · rw [d];exact v.layout.staged
  · rw [st,r]
    exact fun ptr hit => v.key ptr ⟨Stack.child_in v.room cap ptr hit.1,hit.2⟩
  · rw [st,d];exact v.outside cap v.layout.staged_in
  · rw [d,r];exact fun ptr hit => v.key_stable.work ptr ⟨v.layout.staged_in ptr hit.1,hit.2⟩

#print axioms AtKey.inputs
#print axioms AtKey.input_key
#print axioms AtKey.resources

end Crypto.BlsCoreVerify.RISCV64.Stages
