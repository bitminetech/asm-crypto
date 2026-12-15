import Proofs.BlsAggregateKeys.X86Publish
import Proofs.BlsAggregateKeys.X86Boundary

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace entrySaved)
open Crypto.X86_64 (byteView savedReg platformState)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.BlsG1Uncompress.X86_64 (callerLink CallerABI)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 21000
set_option maxHeartbeats 4900000

structure Result (s t : Cpu) : Prop where
  abi : CallerABI s t
  platform : platformState t = platformState s
  status : t.regs.get .rax = BlsAggregateKeys.status (list s)
  post : Post s (byteView t.mem)

theorem cell_read {m n : Mem} {p : Val} (h : (byteView m).cells p = (byteView n).cells p) :
    m.read p = n.read p := by
  simpa [byteView,Arm64.Memory.ofFn] using h

variable {adx : Bool} {base : Val} {s : Session adx base} {t : Cpu}

theorem finish {e} (path : s.path s.cpu e t) (h : Exit s t) :
    s.path s.cpu (e ++ parentTrace restore t) (execute restore t) ∧ Result s.cpu (execute restore t) := by
  have stable p (hit : (callerLink s.cpu).Contains p) :=
    byteView_cells (Session.frozen (s := s) path p (.inr (.inr (.inr (.inl hit)))))
  have link := read_word_of_frame s.res.linkValid stable 0 (by change 0 + 8 ≤ 8;decide)
  simp only [callerLink,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at link
  have ready : ReturnReady s.cpu t := ⟨h.stack,h.live,s.res.returnPC,link,s.saved_valid,
    fun p hit => cell_read (h.saved p (by rw [s.saved_eq];exact hit))⟩
  have z := restore_effect s.cpu t ready
  have run := path.append (embed_main (fragment_replay fragments.2.2.2.2.2.2.2.2.2.2.1 h.pc
    (path.keeps_code ⟨s.res.code.code,s.res.code.separate⟩ s.res.ownCode) s.res.code
    (restore_data _ s.rights h.live (s.return_reads h.stack)) z.live))
  exact ⟨run,⟨z.stack,z.pc,z.saved,z.live⟩,run.keeps_platform,z.status.trans h.value,
    by rw [z.memory];exact h.post⟩

end Crypto.BlsAggregateKeys.X86_64
