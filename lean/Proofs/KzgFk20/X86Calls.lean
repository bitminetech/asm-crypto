import Proofs.KzgFk20.X86Dispatch
import Proofs.KzgFk20.Site

namespace Crypto.Kzg.Fk20.X86_64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect)

def site : Site → Nat
  | .extended => 46
  | .linear => 155
  | .roots => 387
  | .fft => 415
  | .reversal => 442
  | .compress => 472

def delta (adx : Bool) : Site → Int
  | .extended => extendedDelta adx
  | .linear => lincombDelta adx
  | .roots => rootsDelta adx
  | .fft => fftDelta adx
  | .reversal => reversalDelta adx
  | .compress => compressDelta adx

def receiver (adx : Bool) (base : Address) (op : Site) := base + BitVec.ofInt 64 (delta adx op)

def link (base : Address) (op : Site) := base + BitVec.ofNat 64 (site op + 5)

theorem receiver_delta (adx : Bool) (base : Address) (k : Site) :
    receiver adx base k = base + BitVec.ofInt 64 (delta adx k) := by cases k <;> rfl

def entered (adx : Bool) (base : Address) (c : Site) (u : Cpu) := called base (site c) (delta adx c) u

theorem call_transfer (adx : Bool) (base : Address) (c : Site) (u : Cpu) :
    let t := entered adx base c u
    t.rip = receiver adx base c ∧ t.regs.get .rsp = u.regs.get .rsp - 8#64 ∧
    t.mem = u.mem.writeSize .q (u.regs.get .rsp - 8#64) (link base c) ∧ t.ms = u.ms ∧
    ∀ i, i ≠ .rsp → t.regs.get i = u.regs.get i := by
  simp [entered,called,link,receiver_delta,Regs.get_set_same]
  intro i hi
  exact Regs.get_set_ne _ _ _ _ (Ne.symm hi)


variable {s t : Cpu}

def jumpTrace (adx : Bool) (op : Site) (s : Cpu) : Events :=
  [(s.rip,callAt (site op) (delta adx op),[⟨true,s.regs.get .rsp-8#64,8⟩])]

theorem jump_public (adx : Bool) (op : Site) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    jumpTrace adx op s = jumpTrace adx op t := by
  simp only [jumpTrace,pc,sp]

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem jump_ok (adx : Bool) (op : Site) :
    decodeAt adx (site op) = some (callAt (site op) (delta adx op)) := by
  cases op
  · exact (fragments adx).extendedCallOK
  · exact (fragments adx).linearCallOK
  · exact (fragments adx).rootsCallOK
  · exact (fragments adx).fftCallOK
  · exact (fragments adx).reversalCallOK
  · exact (fragments adx).compressCallOK

theorem Ready.jump_path (a : w.Ready b s) (h : Held w.req w.frame s)
    (pc : s.rip = w.base + word (site op))
    (target : canonical (receiver w.adx w.base op) = true) (room : 8 ≤ w.frame.child) :
    w.Parent b s (jumpTrace w.adx op s) (entered w.adx w.base op s) := by

  refine child_call_replay s (site op) (delta w.adx op) pc h.live target a.code a.rights (jump_ok w.adx op)
    ?_ (by cases op <;> decide) ?_
  · cases w.adx <;> cases op <;> decide +kernel
  · rw [h.stack]
    rintro _ ⟨j,hj,rfl⟩
    have u := w.layout.good.link room
    exact a.write _ (.inr (w.layout.child _ (u.inside _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ u.valid j hj))))

#print axioms Ready.jump_path

end Session

end Crypto.Kzg.Fk20.X86_64
