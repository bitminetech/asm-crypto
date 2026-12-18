import Proofs.BlsXmd.ARMBody

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {msg : Input p p.msg} {dst : Input p p.dst}

open Crypto.HMACSHA256.ARM64 (writeWords_word frameEnterEvents frameReturnEvents enteredState
  savedRegister restoreState saveCode restoreCode)

structure Arguments (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) : Prop where
  pc : s.pc = addr c.base 28
  sp : s.sp = p.sp
  live : s.status = .Running
  access : Access c.sc s.mem
  msgReg : s.readReg64 .x0 = msg.region.base
  dstReg : s.readReg64 .x1 = dst.region.base
  workReg : s.readReg64 .x3 = p.work.base
  outReg : s.readReg64 .x4 = p.uniform.base
  message : msg.Encoded s
  tag : dst.Encoded s
  lengthRead : s.mem.canRead (s.readReg64 .x2) 8 = true
  length : s.mem.read64 (s.readReg64 .x2) = BitVec.ofNat 64 p.n
  size : s.mem.read64 p.uniform.base = BitVec.ofNat 64 p.uniform.bytes
  literal : Literal p s
  literalAway : (domainRegion c).Disjoint p.uniform

def outFields (n : Nat) (i : Nat) := if i = 0 then 24#64 else BitVec.ofNat 64 n

theorem Arguments.mem (r : Arguments p msg dst s) :
    (argState s).mem = writeWords s.mem (addr p.uniform.base 8) (outFields p.n) 2 := by
  simp only [argState,Arm64.State.setPC,Arm64.State.setMem,r.outReg,r.length]
  simp [writeWords,outFields,addr,BitVec.add_assoc]

theorem Arguments.publish (r : Arguments p msg dst s) :
    Writes s.mem (argState s).mem (addr p.uniform.base 8) 16 ∧ Published p (argState s).mem 0 := by
  rw [r.mem]
  have w := Writes.words s.mem (addr p.uniform.base 8) (outFields p.n) 2
  have eq := w.word_away (k := 0) (.inl (by decide)) (by decide) (by decide)
  simp only [addr,BitVec.add_zero] at eq
  have word := writeWords_word s.mem (addr p.uniform.base 8) (outFields p.n) 2
  refine ⟨w,eq.trans r.size,?_,?_,?_⟩
  · simpa [outFields,addr] using word 0 (by decide) (by decide)
  · simpa [outFields,addr,BitVec.add_assoc] using word 1 (by decide) (by decide)
  · intro j
    have : j.val < 0 := j.isLt
    omega

structure BoundArgs (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst) (s : CPU) : Prop where
  pc : s.pc = addr c.base 56
  sp : s.sp = p.sp
  live : s.status = .Running
  access : Access c.sc s.mem
  msgReg : s.readReg64 .x19 = msg.region.base
  dstReg : s.readReg64 .x20 = dst.region.base
  length : s.readReg64 .x21 = BitVec.ofNat 64 p.n
  buf : s.readReg64 .x22 = p.buf
  output : s.readReg64 .x23 = p.out
  message : msg.Encoded s
  tag : dst.Encoded s
  header : Published p s.mem 0
  literal : Literal p s

theorem Arguments.bind (r : Arguments p msg dst s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (argEvents s) (argState s) ∧ Frame p s (argState s) ∧ BoundArgs p msg dst (argState s) := by
  have write := r.access.store p.valid p.outputHeld
  have room := p.capacity
  have a := write 8 8 (by omega)
  have b := write 16 8 (by omega)
  have out := r.outReg
  rw [← out] at a b
  have live : (argState s).status = .Running := r.live
  have path := c.fragment (entry_exact c.image).2.1 r.pc loaded live
    (arg_step s r.lengthRead a b) (arg_events s r.lengthRead a b)
  have plain : Plain s (argState s) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨w,header⟩ := r.publish
  have fit : 8+16 ≤ p.uniform.bytes := by omega
  have keep := w.apart p.valid fit r.literalAway
  have lit : Literal p (argState s) := by
    have data := r.literal.data
    have stayed := keep.bytes (i := 0) r.literal.valid (a := oversizeDstPrefix)
      (by simpa [addr] using data) (by change 0+17 ≤ 17;decide)
    exact ⟨r.literal.valid,r.literal.held,r.literal.apart,by simpa [addr] using stayed⟩
  refine ⟨path,plain.out w fit,?_,r.sp,live,r.access.keep w,r.msgReg,r.dstReg,r.length,?_,?_,
    r.message.keep (w.apart p.valid fit msg.uniform),r.tag.keep (w.apart p.valid fit dst.uniform),
    header,lit⟩
  · change s.pc+28 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  · change s.readReg64 .x3+8 = _
    rw [r.workReg];rfl
  · change s.readReg64 .x4+24 = _
    rw [out];rfl

theorem BoundArgs.branch (r : BoundArgs p msg dst s) : tagEnd s = p.tagPC := by
  have count : s.mem.read64 (dst.region.base+16) = BitVec.ofNat 64 p.dst.size := r.tag.count
  have dom := p.domain.dst
  rw [tagEnd,r.dstReg,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),r.pc,addr,
    BitVec.add_assoc,Plan.tagPC]
  split <;> rfl

theorem BoundArgs.test (r : BoundArgs p msg dst s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (tagTestEvents s) (tagTestState s) ∧ Frame p s (tagTestState s) ∧
    TagStart p msg dst (tagTestState s) ∧ Literal p (tagTestState s) := by
  obtain ⟨a,b⟩ := dst.words r.access
  rw [← r.dstReg] at a b
  have live : (tagTestState s).status = .Running := r.live
  have path := c.fragment (entry_exact c.image).2.2 r.pc loaded live
    (tagTest_step s a b) (tagTest_events s a b)
  have plain : Plain s (tagTestState s) := ⟨rfl,rfl,rfl,rfl⟩
  have st : Stable p (tagTestState s) :=
    ⟨r.sp,live,r.length,r.buf,r.output,by
      change s.readReg64 .x22+360 = _
      rw [r.buf,p.buf_data],r.access⟩
  have enc : EncodedByteList s.mem dst.region.base dst.list := r.tag
  refine ⟨path,plain.unchanged rfl,⟨⟨st,r.header,r.msgReg,r.message⟩,r.branch,?_,?_,r.tag⟩,
    ⟨r.literal.valid,r.literal.held,r.literal.apart,r.literal.data⟩⟩
  · change s.readReg64 .x20+s.mem.read64 (s.readReg64 .x20+8#64) = _
    rw [r.dstReg,enc.offset];rfl
  · change s.mem.read64 (s.readReg64 .x20+16#64) = _
    rw [r.dstReg];exact enc.count

#print axioms Arguments.mem
#print axioms Arguments.publish
#print axioms Arguments.bind
#print axioms BoundArgs.branch
#print axioms BoundArgs.test

end Crypto.BlsXmd.ARM64
