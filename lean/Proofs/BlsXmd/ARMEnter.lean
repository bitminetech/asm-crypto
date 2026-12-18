import Proofs.BlsXmd.ARMArgumentRun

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

def lengthRegion (s : CPU) : Region := ⟨s.readReg64 .x2,8⟩

structure Enter (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) : Prop where
  pc : s.pc = c.base
  live : s.status = .Running
  stack : s.sp - 96#64 = p.sp
  align : s.spAligned = true
  held : ∀ q, p.save.Contains q → c.sc.exclusive q
  access : Access c.sc s.mem
  msgReg : s.readReg64 .x0 = msg.region.base
  dstReg : s.readReg64 .x1 = dst.region.base
  workReg : s.readReg64 .x3 = p.work.base
  outReg : s.readReg64 .x4 = p.uniform.base
  message : msg.Encoded s
  tag : dst.Encoded s
  lengthValid : (lengthRegion s).Valid
  lengthHeld : ∀ q, (lengthRegion s).Contains q → c.sc.shared q
  lengthAway : (lengthRegion s).Disjoint p.save
  length : s.mem.read64 (s.readReg64 .x2) = BitVec.ofNat 64 p.n
  size : s.mem.read64 p.uniform.base = BitVec.ofNat 64 p.uniform.bytes
  literal : Literal p s
  literalAway : (domainRegion c).Disjoint p.uniform
  literalSave : (domainRegion c).Disjoint p.save

theorem Enter.stack_ok (r : Enter p msg dst s) : Stack s := by
  have w := r.access.store (w := p.save) p.saves r.held
  have read := r.access.load (w := p.save) p.saves (fun q h => .inr (r.held q h))
  refine ⟨r.align,?_,?_⟩
  · intro j
    rw [r.stack]
    exact w (8*j.val) 8 (by change _ ≤ 96;omega)
  · intro j
    rw [r.stack]
    exact read (8*j.val) 8 (by change _ ≤ 96;omega)

def start (s : CPU) := enteredState s 96

theorem Enter.save_writes (r : Enter p msg dst s) :
    Writes s.mem (start s).mem (addr p.save.base 0) 96 := by
  have reg : (addr p.save.base 0) = s.sp-96#64 := by simp [addr,Plan.save,r.stack]
  rw [reg]
  exact Writes.words s.mem (s.sp-96#64) (fun i => s.readReg64 (savedRegister i)) 12

theorem Enter.saved (r : Enter p msg dst s) : Arguments p msg dst (start s) := by
  have w := r.save_writes
  have same (z : Region) (sep : z.Disjoint p.save) : Same s.mem (start s).mem z :=
    w.apart (w := p.save) p.saves (by change 0+96 ≤ 96;decide) sep
  have rights := r.access.keep w
  have literal := same _ r.literalSave
  have data := literal.bytes (i := 0) r.literal.valid (a := oversizeDstPrefix)
    (by simpa [addr] using r.literal.data) (by change 0+17 ≤ 17;decide)
  refine ⟨?_,r.stack,r.live,rights,r.msgReg,r.dstReg,r.workReg,r.outReg,
    r.message.keep (same _ msg.saved),r.tag.keep (same _ dst.saved),?_,?_,?_,
    ⟨r.literal.valid,r.literal.held,r.literal.apart,by simpa [addr] using data⟩,r.literalAway⟩
  · change s.pc + 28#64 = _
    rw [r.pc];rfl
  · have g := rights.load r.lengthValid (fun q h => .inl (r.lengthHeld q h)) 0 8
      (by change 0+8 ≤ 8;decide)
    simp only [lengthRegion,addr,BitVec.add_zero] at g
    exact g
  · have eq := (same _ r.lengthAway).word r.lengthValid 0 (by change 0+8 ≤ 8;decide)
    simp [addr,lengthRegion] at eq
    exact eq.trans r.length
  · have room := p.capacity
    have eq := (same p.uniform (fun q g => p.saveOutput q g.symm)).word p.valid 0 (by omega)
    simp [addr] at eq
    exact eq.trans r.size

def enterEvents (s : CPU) :=
  frameEnterEvents s.pc s.sp 96 ++ argEvents (start s) ++ tagTestEvents (argState (start s))

theorem Enter.enter (r : Enter p msg dst (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ t, c.Path s (enterEvents (c.cpu s)) t ∧ Frame p (start (c.cpu s)) (c.cpu t) ∧
      TagStart p msg dst (c.cpu t) ∧ Literal p (c.cpu t) := by
  have init := local_path c (r.stack_ok.enter (entry_exact c.image).1 r.pc loaded.worker_view r.live)
    (checkStraightLine_permitted (entry_exact c.image).1)
  obtain ⟨step,f,ready⟩ := r.saved.bind (init.keeps_code loaded.worker_view)
  have joined := init.append step
  obtain ⟨test,g,tag,lit⟩ := ready.test (joined.keeps_code loaded.worker_view)
  obtain ⟨out,run,eq⟩ := c.lift (joined.append test)
  refine ⟨out,run,?_,?_,?_⟩ <;> rw [← eq]
  · exact f.trans g
  · exact tag
  · exact lit

#print axioms Enter.stack_ok
#print axioms Enter.save_writes
#print axioms Enter.saved
#print axioms Enter.enter

end Crypto.BlsXmd.ARM64
