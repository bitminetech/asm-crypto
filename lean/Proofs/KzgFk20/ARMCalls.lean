import Proofs.KzgFk20.ARMDispatch
import Proofs.KzgFk20.Site

namespace Crypto.Kzg.Fk20.ARM64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def site : Site → Nat
  | .extended => 64
  | .linear => 152
  | .roots => 296
  | .fft => 316
  | .reversal => 332
  | .compress => 356

def delta : Site → Int
  | .extended => Image.arm64ExtendedDelta
  | .linear => Image.arm64LincombDelta
  | .roots => Image.arm64RootsDelta
  | .fft => Image.arm64FftDelta
  | .reversal => Image.arm64ReversalDelta
  | .compress => Image.arm64CompressDelta

def receiver (base : Address) (op : Site) := base + BitVec.ofInt 64 (delta op)

def link (base : Address) (op : Site) := base + BitVec.ofNat 64 (site op + 4)

def entered (c : Site) (u : State) := execute (callAt (site c) (delta c)) u

theorem call_transfer (base : Address) (c : Site) (u : State)
    (pc : u.pc = base + BitVec.ofNat 64 (site c)) :
    let t := entered c u
    t.pc = receiver base c ∧ t.readReg64 .lr = link base c ∧ t.sp = u.sp ∧ t.mem = u.mem ∧
    t.status = u.status ∧ ∀ i : BitVec 5, i ≠ 30#5 → t.regs.regs i = u.regs.regs i := by
  have target : u.pc + BitVec.ofInt 64 (delta c - site c) = receiver base c := by
    rw [pc,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,← add_sub_assoc,add_sub_cancel_left]
    rfl
  simp only [entered,callAt,Crypto.Poly1305.ARM64.call_state,target,link]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_⟩
  · simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,pc,
      BitVec.add_assoc,BitVec.ofNat_add]
  · intro i ne
    simp [State.setPC,State.writeReg64,RegFile.write,ne]


variable {s t : State}

def jumpTrace (op : Site) (s : State) : Events :=
  [instructionObservation (callAt (site op) (delta op)) s]

theorem jump_public (op : Site) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    jumpTrace op s = jumpTrace op t := by
  simp [jumpTrace,instructionObservation,callAt,dataAccesses,execInstWithSvc,
    State.setPC,State.writeReg64,pc,sp]

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem jump_ok (op : Site) :
    Crypto.Poly1305.ARM64.decodeAt wrapper (site op) = some (callAt (site op) (delta op)) := by
  cases op
  · exact fragments.extendedCallOK
  · exact fragments.linearCallOK
  · exact fragments.rootsCallOK
  · exact fragments.fftCallOK
  · exact fragments.reversalCallOK
  · exact fragments.compressCallOK

theorem Ready.jump_path (a : w.Ready b s) (h : Held w.req w.frame s)
    (pc : s.pc = w.base + word (site op)) :
    w.Parent b s (jumpTrace op s) (entered op s) := by

  exact jump (jump_ok op) (.call _) pc (by cases op <;> decide)
    a.code h.live ((call_transfer w.base op _ pc).2.2.2.2.1.trans h.live)

#print axioms Ready.jump_path

end Session

end Crypto.Kzg.Fk20.ARM64
