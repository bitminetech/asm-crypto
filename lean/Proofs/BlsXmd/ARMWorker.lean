import Proofs.BlsXmd.ARMExit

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

structure WorkerPost (p : Plan c) (s t : CPU) : Prop where
  output : EncodedByteList t.mem p.uniform.base (outputList p.uniform.bytes p.msg p.dst p.n)
  returned : t.pc = s.readReg64 .lr
  live : t.status = .Running
  success : t.readReg64 .x0 = 0#64
  abi : ProfileABI c.image.fast s t
  rights : Access c.sc t.mem
  unchanged : ∀ r : Region, r.Disjoint p.save → r.Disjoint (stackRegion p.sp 416) →
    r.Disjoint p.work → r.Disjoint p.uniform → Same s.mem t.mem r

theorem Enter.finish (r : Enter p msg dst s) (f : Frame p (start s) t) (h : Complete p t) :
    WorkerPost p s (restoreState (zeroStatus t) 96) := by
  have saved : Saved s (zeroStatus t) := (r.retained f h.stable).keep rfl rfl
  have abi : ProfileABI c.image.fast s (restoreState (zeroStatus t) 96) :=
    saved.abi f.platform f.vectors f.scalar f.flags f.thread
  refine ⟨h.encoded,saved.restored.1,h.stable.live,saved.restored.2.2.1,abi,h.stable.rights,?_⟩
  intro z a b d e
  have eq := r.save_writes.apart (w := p.save) p.saves (by change 0+96 ≤ 96;decide) a
  exact eq.trans (f.away z b d e)

def WorkerTrace (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) (events : List InstructionObservation) : Prop :=
  ∃ body, BodyTrace p msg dst body ∧
    events = (enterEvents s ++ body) ++ exitEvents c p.sp (s.readReg64 .lr)

noncomputable def Plan.workerCost (p : Plan c) := 19+p.bodyCost+8

theorem WorkerTrace.bound (h : WorkerTrace p msg dst s events) :
    events.length ≤ p.workerCost := by
  obtain ⟨body,tr,rfl⟩ := h
  rw [List.length_append,List.length_append,Plan.workerCost]
  change 19+body.length+8 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_left tr.bound _) _

theorem Enter.worker (r : Enter p msg dst (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ t log, c.Path s log t ∧ WorkerPost p (c.cpu s) (c.cpu t) ∧
      WorkerTrace p msg dst (c.cpu s) log := by
  obtain ⟨first,head,f,tag,literal⟩ := r.enter loaded
  obtain ⟨last,body,middle,g,done,tr⟩ := tag.body literal (loaded.keep head)
  have path := head.append middle
  have frame := f.trans g
  have ret := done.leave (r.retained frame done.stable) (loaded.keep path).worker_view
  obtain ⟨out,tail,eq⟩ := c.lift ret
  refine ⟨out,_,path.append tail,?_,body,tr,rfl⟩
  rw [← eq];exact r.finish frame done

#print axioms Enter.finish
#print axioms WorkerTrace.bound
#print axioms Enter.worker

end Crypto.BlsXmd.ARM64
