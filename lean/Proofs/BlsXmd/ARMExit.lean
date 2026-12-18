import Proofs.BlsXmd.ARMEnter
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

theorem Enter.retained (r : Enter p msg dst s) (f : Frame p (start s) t) (h : Stable p t) :
    Saved s t := by
  have sp := h.stack.trans r.stack.symm
  have keep := f.away _ p.saveStack p.saveWork p.saveOutput
  refine ⟨sp,?_,?_,?_⟩
  · unfold Arm64.State.spAligned
    rw [sp]
    exact r.stack_ok.saved.aligned
  · intro i
    rw [h.stack]
    exact h.rights.load (w := p.save) p.saves (fun q g => .inr (r.held q g))
      (8* i.val) 8 (by change _ ≤ 96;omega)
  · intro i
    rw [h.stack]
    have eq := keep.word p.saves (8* i.val) (by change _ ≤ 96;omega)
    refine eq.trans ?_
    change (start s).mem.read64 (p.sp + BitVec.ofNat 64 (8* i.val)) = _
    rw [← r.stack]
    exact r.stack_ok.saved.values i

theorem saved_index : ∀ i : Fin 13, i.val ≠ 0 →
    ∃ j : Fin 12, savedRegister j.val = .gpr (BitVec.ofNat 5 (18+ i.val)) := by
  decide +kernel

theorem Saved.abi {fast : Bool} (h : Saved s t)
    (platform : t.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5))
    (vectors : PreservedVectors s t) (scalar : fast = false → t.vregs = s.vregs)
    (flags : t.fpsr = s.fpsr) (thread : t.tpidrEl0 = s.tpidrEl0) :
    ProfileABI fast s (restoreState t 96) := by
  obtain ⟨_,sp,_,_,words⟩ := h.restored
  refine ⟨?_,sp,vectors,scalar,flags,thread⟩
  funext i
  change (restoreState t 96).readReg64 (.gpr (BitVec.ofNat 5 (18+ i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (18+ i.val)))
  by_cases a : i.val = 0
  · rw [a];exact platform
  obtain ⟨j,eq⟩ := saved_index i a
  rw [← eq]; exact words j

def zeroStatus (s : CPU) := (s.writeReg64 .x0 0).setPC (s.pc+4)

def exitEvents (c : Context) (sp link : Address) : List InstructionObservation :=
  [⟨addr c.base 564,addr c.base 568,sp,sp,[]⟩] ++
    frameReturnEvents (addr c.base 568) sp 96 link

theorem Complete.leave (h : Complete p t) (saved : Saved s t)
    (loaded : (c.code .worker).CodeLoaded t.mem) :
    c.Local t (exitEvents c p.sp (s.readReg64 .lr)) (restoreState (zeroStatus t) 96) := by
  have pc : (zeroStatus t).pc = addr c.base 568 := by
    change t.pc + 4 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  have ev : decodedEvents [constant .x0 0] t =
      [⟨t.pc,(zeroStatus t).pc,t.sp,t.sp,[]⟩] := by rfl
  have run := c.fragment (loop_exact c.image).2.1 h.pc loaded
    (show (zeroStatus t).status = .Running from h.stable.live) (by rfl) ev
  have saved' : Saved s (zeroStatus t) := saved.keep rfl rfl
  have finish := local_path c (saved'.leave (loop_exact c.image).2.2 pc
    (run.keeps_code loaded) h.stable.live) (checkStraightLine_permitted (loop_exact c.image).2.2)
  have log := run.append finish
  rw [pc,h.pc,show (zeroStatus t).sp = t.sp from rfl,h.stable.stack] at log
  exact log

#print axioms Enter.retained
#print axioms saved_index
#print axioms Saved.abi
#print axioms Complete.leave

end Crypto.BlsXmd.ARM64
