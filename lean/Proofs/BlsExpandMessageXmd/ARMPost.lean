import Proofs.BlsExpandMessageXmd.ARMBind

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

open Crypto.Baseline hiding Address
open Crypto.BlsXmd.ARM64 (Context Plan Part Input Stack Saved Plain ProfileABI ReadyCode Code
  Access Writes Same Holds Enter WorkerPost WorkerTrace WorkerPublic Return Schedule
  lengthRegion domainRegion programRegion vector_registers hashText Window)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents frameReturnEvents restoreState savedRegister
  writeWords_canRead writeWords_word)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Mul.ARM64 (code_view)
open Crypto.HMACSHA256 (stackRegion EncodedByteList BorrowedNative)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Kzg.FrPow.ARM64 (modelStep modelEnvironment)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {c : Context} {s t u : State} {log : List InstructionObservation}

variable (r : Request c s)

def Request.output (r : Request c s) :=
  outputList r.uniform.extent r.message.value.bytes r.tag.value.bytes (len s).toNat

structure Post (r : Request c s) (t : State) : Prop where
  status : t.readReg64 .x0 = (route s).code
  returned : t.pc = s.readReg64 .lr
  live : t.status = .Running
  abi : ProfileABI c.image.fast s t
  good : route s = .expand → EncodedByteList t.mem r.uniform.region.base r.output
  failed : route s ≠ .expand → Same s.mem t.mem r.uniform.region ∧ Same s.mem t.mem r.scratch.region

theorem Request.recovered (ok : route s = .expand) (front : Front (wrapper c) s)
    (post : WorkerPost (r.plan ok) (workerEntry c s) t) : Saved s t := by
  have same := post.unchanged (slots s) r.ownInner r.ownStack r.ownWork r.ownOutput
  have st := call_stable c s
  have sp : t.sp = s.sp-96#64 := post.abi.stack.trans st.sp
  refine ⟨sp,?_,?_,?_⟩
  · unfold State.spAligned;rw [sp];exact front.stack.saved.aligned
  · intro i
    rw [sp]
    exact post.rights.load r.slotsValid (fun q g => .inr (r.slotsHeld q g))
      (8* i.val) 8 (by change _ ≤ 96;omega)
  · intro i
    rw [sp]
    have eq := same.word r.slotsValid (8* i.val) (by change _ ≤ 96;omega)
    rw [st.mem] at eq
    exact eq.trans (front.stack.saved.values i)

theorem Request.accept (ok : route s = .expand) (front : Front (wrapper c) s)
    (post : WorkerPost (r.plan ok) (workerEntry c s) t) : Post r (restoreState t 96) := by
  have saved := r.recovered ok front post
  have plain := call_plain c s
  have a := post.abi
  have abi : ProfileABI c.image.fast s (restoreState t 96) :=
    saved.abi ((congrFun a.nonvolatile 0).trans plain.platform)
      (a.vectors.trans (vector_registers plain.vectors))
      (fun slow => (a.scalar slow).trans plain.vectors)
      (a.fpsr.trans plain.flags) (a.threadPointer.trans plain.thread)
  refine ⟨?_,saved.restored.1,post.live,abi,fun _ => post.output,fun bad => False.elim (bad ok)⟩
  rw [ok]
  exact saved.restored.2.2.1.trans post.success

def rejected (s : State) := restoreState (reported (route s) (before s)) 96

theorem Request.reject (no : route s ≠ .expand) (front : Front (wrapper c) s) :
    Post r (rejected s) := by
  have saved : Saved s (reported (route s) (before s)) := front.saved.keep rfl rfl
  have plain := initial_plain s
  have abi : ProfileABI c.image.fast s (rejected s) :=
    saved.abi plain.platform (vector_registers plain.vectors) (fun _ => plain.vectors)
      plain.flags plain.thread
  have stable := gate_stable (start s) (route s)
  have mem : (rejected s).mem = (start s).mem := stable.mem
  refine ⟨saved.restored.2.2.1,saved.restored.1,stable.live.trans front.live,abi,
    fun yes => False.elim (no yes),?_⟩
  intro _
  rw [mem]
  exact ⟨r.saved (fun q h => r.ownOutput q h.symm),r.saved (fun q h => r.ownWork q h.symm)⟩

def failLog (s : State) := events s ++ rejectEvents (before s) (s.readReg64 .lr)

theorem Front.reject (h : Front (wrapper c) s) (no : route s ≠ .expand) :
    c.Local s (failLog s) (rejected s) := by
  have pc : (before s).pc = addr (wrapper c) (destination (route s)) := h.gates.pc
  have code := h.head.keeps_code (show (c.code .wrapper).CodeLoaded s.mem from h.loaded)
  have live : (before s).status = .Running := (gate_stable _ _).live.trans h.live
  have tail := reject_replay no h.saved pc code live
  have allowed : (report (route s) :: restoreCode 96).all localInstruction = true := by
    generalize route s = p
    cases p <;> decide +kernel
  exact h.head.append (link tail allowed)

#print axioms Request.recovered
#print axioms Request.accept
#print axioms Request.reject
#print axioms Front.reject

end Crypto.BlsExpandMessageXmd.ARM64
