import Proofs.Secp256k1PointMul.RISCVInvocation

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.Poly1305.RISCV64 (caller_enter_execution)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.Secp256k1.PointAdd.RISCV64 (read64_granted write64_granted)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Baseline (Region)

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

structure EntryFrame (base : Addr) (s t : CPU) (events : List (List Access)) : Prop where
  path : Replay (imagesAt base) s events t
  stack : t.reg 2#5 = s.reg 2#5 - 400#64
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p

theorem EntryFrame.keeps_read {base : Addr} {s t : CPU} {events} (f : EntryFrame base s t events)
    {r : Region} (h : Readable s.mem r) : Readable t.mem r := by
  refine ⟨h.valid, fun p near => ?_⟩
  have read : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.read p near
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
    f.path.keeps_access (.read p .byte) read

theorem EntryFrame.keeps_write {base : Addr} {s t : CPU} {events} (f : EntryFrame base s t events)
    {r : Region} (h : Writable s.mem r) : Writable t.mem r := by
  refine ⟨h.valid, fun p near => ?_⟩
  have write : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.write p near
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
    f.path.keeps_access (.write p .byte) write

theorem EntryFrame.extend {base : Addr} {s t u : CPU} {before after}
    (f : EntryFrame base s t before) (more : Replay (imagesAt base) t after u)
    (same : u.reg 2#5 = t.reg 2#5)
    (outside : ∀ p, ¬(frame s).Contains p → u.mem.cells p = t.mem.cells p) :
    EntryFrame base s u (before ++ after) :=
  ⟨f.path.append more, same.trans f.stack, fun p h => (outside p h).trans (f.outside p h)⟩

theorem save_entry {base : Addr} {s : CPU} (c : Invocation base s) :
    let out := execute saveCode s
    EntryFrame base s out (observations saveCode s) ∧ out.pc = base + 28#64 ∧
      out.regs = (s.put 2#5 (s.reg 2#5 - 400#64)).regs ∧
      out.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (saved s).base
        (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13 := by
  let out := execute saveCode s
  have native := caller_enter_execution s 288
  have next : out = Crypto.Poly1305.RISCV64.execute (Crypto.Poly1305.RISCV64.callerEnter 288) s :=
    execute_liftPoly _ _
  have regs : out.regs = (s.put 2#5 (s.reg 2#5 - 400#64)).regs := by rw [next]; exact native.1
  have sp : out.reg 2#5 = s.reg 2#5 - 400#64 := by
    change (if (2#5 : BitVec 5) = 0 then 0#64 else out.regs[2]) = _
    rw [regs]
    simp [Crypto.RISCV64.CPU.put]
  have pc : out.pc = base + 28#64 := by rw [next, native.2.1, c.pc]
  have memory : out.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (saved s).base
      (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13 := by
    rw [next]
    exact native.2.2
  have path := fragment_replay (boundary_checked base).1
    (show s.pc = base + 0#64 by simpa using c.pc) c.loaded (c.executable .main) c.save_granted
  refine ⟨⟨path, sp, ?_⟩, pc, regs, memory⟩
  intro p outside
  have range := Crypto.HMACSHA256.regionSlice_valid _ 880 104 c.stackRead.valid (by change 984 ≤ 992; decide)
  have away : ¬(saved s).Contains p := by
    rw [saved_slice]
    exact fun inside => outside (regionSlice_inside _ 880 104 c.stackRead.valid (by change 984 ≤ 992; decide) p inside)
  rw [memory]
  exact writeWords_outside _ _ _ 13 p (caller_outside_delta _ ((saved_slice s).symm ▸ range) p away)

end Crypto.Secp256k1.PointMul.RISCV64
