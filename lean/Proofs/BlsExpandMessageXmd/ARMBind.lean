import Proofs.BlsExpandMessageXmd.ARMRequest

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

theorem save_writes (s : State) :
    Writes s.mem (start s).mem (addr (slots s).base 0) 96 := by
  rw [show addr (slots s).base 0 = s.sp-96#64 by simp [addr,slots]]
  exact Writes.words s.mem _ (fun i => s.readReg64 (savedRegister i)) 12

theorem call_stable (c : Context) (s : State) : Stable (start s) (workerEntry c s) :=
  (gate_stable (start s) (route s)).trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem call_plain (c : Context) (s : State) : Plain s (workerEntry c s) :=
  (initial_plain s).trans ⟨rfl,rfl,rfl,rfl⟩

include r in
theorem Request.saved {z : Region} (sep : z.Disjoint (slots s)) : Same s.mem (start s).mem z :=
  (save_writes s).apart r.slotsValid (by change 0+96 ≤ 96;decide) sep

theorem Request.source (ok : route s = .expand) {base : Address} (x : Source c s base) :
    (r.input ok x).Encoded (workerEntry c s) := by
  have same := r.saved (r.separate (a := x.region) x.held r.slotsHeld)
  have enc := x.encoded.preserved x.layout x.accessible x.valid same
  change EncodedByteList (workerEntry c s).mem base x.value
  rw [(call_stable c s).mem]
  exact enc

theorem Request.worker (front : Front (wrapper c) s) (ok : route s = .expand) :
    Enter (r.plan ok) (r.input ok r.message) (r.input ok r.tag) (workerEntry c s) := by
  have st := call_stable c s
  have lengthReg : lengthRegion (workerEntry c s) = lengthRegion s := by
    unfold lengthRegion;rw [st.p2];rfl
  have lit := r.saved (r.separate (a := domainRegion c) r.literalHeld r.slotsHeld)
  have data := lit.bytes (i := 0) r.literalValid (a := oversizeDstPrefix)
    (by simpa [addr] using r.literal) (by change 0+17 ≤ 17;decide)
  refine ⟨rfl,st.live.trans front.live,?_,?_,r.innerHeld,?_,st.p0,st.p1,st.p3,st.p4,
    r.source ok r.message,r.source ok r.tag,?_,?_,?_,?_,?_,
    ⟨r.literalValid,r.literalHeld,r.separate r.literalHeld r.scratch.held,?_⟩,
    r.separate r.literalHeld r.uniform.held,r.separate r.literalHeld r.innerHeld⟩
  · rw [st.sp];rfl
  · unfold State.spAligned
    rw [st.sp];exact front.stack.saved.aligned
  · rw [st.mem];exact r.rights.keep (save_writes s)
  · rw [lengthReg];exact r.lengthValid
  · rw [lengthReg];exact r.lengthHeld
  · rw [lengthReg];exact r.separate r.lengthHeld r.innerHeld
  · rw [st.mem,st.p2]
    change (start s).mem.read64 (s.readReg64 .x2) = BitVec.ofNat 64 (len s).toNat
    rw [start_word _ front.headers.away2,BitVec.ofNat_toNat]
    rfl
  · rw [st.mem]
    change (start s).mem.read64 (s.readReg64 .x4) = BitVec.ofNat 64 r.uniform.extent
    rw [start_word _ front.headers.away4,← r.uniform.size,BitVec.ofNat_toNat];rfl
  · rw [st.mem];simpa [addr] using data

#print axioms save_writes
#print axioms call_stable
#print axioms call_plain
#print axioms Request.saved
#print axioms Request.source
#print axioms Request.worker

end Crypto.BlsExpandMessageXmd.ARM64
