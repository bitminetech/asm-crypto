import Proofs.BlsFpFromBytes64.X86Dispatch

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86
open Crypto.ChaCha20.X86_64 (execute)

theorem entered_effect {base : Val} (c : Invocation profile base) (i : Stage) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 i.setupOffset) (live : s.ms = none) :
    Entered i base s (entered i s) := by
  let before := args i s
  have prep := prepare i base s live pc
  have beforeLive : before.ms = none := prep.live.trans live
  have cursor : before.rip = base + BitVec.ofNat 64 i.callOffset := prep.pc
  have target : canonical (before.rip + 5#64 + BitVec.ofInt 64 (i.delta - (i.callOffset + 5))) = true := by
    rw [cursor, i.exact_destination]
    have nz : 0 < Crypto.Keccak256.byteLength (i.callee.bytes profile) := by cases i <;> cases profile <;> decide +kernel
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using ((c.codeAuthority i.callee).code 0 nz).1
  rw [entered, Stage.call, callAt, step_call_rel _ beforeLive target]
  constructor <;>
    simp [prep.pc, i.resume, before, prep.stack, prep.saved, prep.output, prep.left, prep.right,
      prep.memory, prep.live, live, args, Regs.get_set_same, Regs.get_set_ne]
  simpa only [i.resume] using i.exact_destination base

end Crypto.BlsFpFromBytes64.X86_64
