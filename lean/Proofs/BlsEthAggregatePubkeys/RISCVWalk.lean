import Proofs.BlsEthAggregatePubkeys.RISCVCaller

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted)
open Crypto.BlsG1Compress.RISCV64 (Caller scope PhysicalCompression)
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000

inductive Walk (s : Session) : Position → Events → Position → Prop where
  | native {t u : Position} {e} (run : NativeRun s.sched t.tick t.machine t.cpu e u.machine u.cpu)
      (time : u.tick = t.tick + e.length) : Walk s t e u
  | compression {t u : Position} {e} (c : Caller (compressBase s.cpu.pc)) (env : c.Environment)
      (entry : c.cpu = t.cpu) (machine : env.machine = t.machine)
      (sub : ∀ p, (scope (compressBase s.cpu.pc) c.cpu).protected p → (sc s.cpu).protected p)
      (schedule : env.schedule = restrictSchedule (shifted s.sched t.tick) sub)
      (run : PhysicalCompression env e u.cpu u.machine)
      (time : u.tick = t.tick + e.length) : Walk s t e u
  | append {t u v : Position} {e f} (a : Walk s t e u) (b : Walk s u f v) : Walk s t (e ++ f) v

structure Track (s : Session) (t : Position) (e : Events) (u : Position) : Prop where
  walk : Walk s t e u
  state : StateAgrees u.machine u.cpu
  system : SystemRegistersAgree t.machine u.machine
  gp : u.cpu.reg 3#5 = t.cpu.reg 3#5
  tp : u.cpu.reg 4#5 = t.cpu.reg 4#5
  frame : ∀ p, (sc s.cpu).protected p → ¬(sc s.cpu).exclusive p → u.cpu.mem.cells p = t.cpu.mem.cells p
  owned : ∀ i ∈ e, ∀ a ∈ i, CallAccess (sc s.cpu) (memoryEvent a)

variable {s : Session} {t u v : Position} {e f : Events}

theorem Route.track (a : Route s t e u) : Track s t e u :=
  ⟨.native a.path.run a.tick,a.path.state,a.path.system,a.gp,a.tp,a.path.frame,a.path.owned⟩

theorem Track.append (a : Track s t e u) (b : Track s u f v) : Track s t (e ++ f) v := by
  refine ⟨.append a.walk b.walk,b.state,a.system.trans b.system,b.gp.trans a.gp,b.tp.trans a.tp,
    fun p h no => (b.frame p h no).trans (a.frame p h no),?_⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (a.owned i) (b.owned i)

theorem Track.live (a : Track s s.first e t) : Live s t :=
  ⟨s.board.of_system a.system,a.state,fun p h => a.frame p (.inl h) (fun w => s.res.separated p w h)⟩

end Crypto.BlsEthAggregatePubkeys.RISCV64
