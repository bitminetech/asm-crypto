import Proofs.BlsG1AddAffine.ARMStart

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

def keepsPointers (reg : Nat) : Bool := decide (18 ≤ reg)

theorem keeps_pointers {l : Layout} {s t : State} (before : Pointers l s)
    (after : RegisterFrame keepsPointers s t) (stack : t.sp = s.sp) : Pointers l t :=
  ⟨(after.regs 20 (by decide)).trans before.first, (after.regs 21 (by decide)).trans before.second,
    (after.regs 19 (by decide)).trans before.dst, stack.trans before.work⟩

theorem placed_of_scan {base : Word} {start s t : State} {off next : Nat}
    (before : AtWrapper base start s off) (frame : RegisterFrame keepsPointers s t)
    (mem : t.mem = s.mem) (stack : t.sp = s.sp)
    (live : t.status = s.status) (pc : t.pc = base + BitVec.ofNat 64 next) : AtWrapper base start t next := by
  refine ⟨keeps_pointers before.pointers frame stack, pc, live.trans before.live,
    fun r => by rw [mem]; exact before.code r, ?_⟩
  constructor <;> rw [mem]
  exacts [before.context.perms, before.context.readable, before.context.modulus, before.context.inverse]

theorem replay_local {base : Word} {s : State} {off : Nat} {operations : List Instr}
    (verified : checkStraightLine program off operations = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : ImagesLoaded base s) (live : (runDecoded operations s).status = .Running) :
    ∃ trace, Replay (Image.wrapper.program base) s operations trace (runDecoded operations s) ∧
      LinkedExecution base s trace (runDecoded operations s) := by
  obtain ⟨trace, replay⟩ := fragment_replay verified pc (code .wrapper) live
  exact ⟨trace, replay, replay_linked (routine := .wrapper) replay (checkStraightLine_permitted verified)⟩

end Crypto.BlsG1AddAffine.ARM64
