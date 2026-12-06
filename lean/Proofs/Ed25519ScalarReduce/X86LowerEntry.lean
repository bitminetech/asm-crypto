import Proofs.Ed25519ScalarReduce.X86EntryFragments

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Ed25519.PublicKey.X86_64 (snapshotWords_frame)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (byteView byteView_read)

def beforeFirst (s : Cpu) := run mulLowerArgs (afterSnapshots s)

theorem prefix_effect (s : Cpu) (live : s.ms = none) :
    execute (setup ++ mulLowerArgs) s = beforeFirst s := by
  rw [execute_append, exact_setup_effect s live]
  rfl

theorem Invocation.first_arguments {base : Val} (call : Invocation base) :
    let before := beforeFirst call.cpu
    let stack := (snapshotRegion call.cpu).base
    let pool := (poolRegion base).base
    before.rip = base + 112 ∧ before.regs.get .rsp = stack ∧
      before.regs.get .rdi = stack ∧ before.regs.get .rsi = pool + 72 ∧
      before.regs.get .rdx = pool ∧ before.regs.get .rcx = stack + 64 ∧
      before.regs.get .rbx = call.cpu.regs.get .rsi ∧ before.regs.get .rbp = pool ∧
      before.mem = (afterSnapshots call.cpu).mem ∧ before.ms = none := by
  have view := captured_fields base call.cpu call.live call.entry
  have Stack := snapshot_preserves call.cpu .rsp call.live (by decide)
  have Modulus := snapshot_preserves call.cpu .rbp call.live (by decide)
  have Output := snapshot_preserves call.cpu .rbx call.live (by decide)
  have args := mulLower_arguments (afterSnapshots call.cpu) Stack.2
  have sp : (afterSnapshots call.cpu).regs.get .rsp = (snapshotRegion call.cpu).base := Stack.1.trans view.stack
  have pool : (afterSnapshots call.cpu).regs.get .rbp = (poolRegion base).base := Modulus.1.trans view.pool
  have out : (afterSnapshots call.cpu).regs.get .rbx = call.cpu.regs.get .rsi := Output.1.trans view.output
  have awake : (execute (setup ++ mulLowerArgs) call.cpu).ms = none := by
    rw [prefix_effect call.cpu call.live]
    exact args.live
  have pc := prefix_rip call.cpu awake
  rw [prefix_effect call.cpu call.live, call.entry] at pc
  exact ⟨pc, args.stack.trans sp, args.first.trans sp, args.second.trans (congrArg (· + 72) pool),
    args.third.trans pool, args.fourth.trans (congrArg (· + 64) sp), args.resultPointer.trans out,
    args.modulusPointer.trans pool, args.memory, args.live⟩

theorem Invocation.snapshot_outside {base : Val} (call : Invocation base) (p : Val)
    (outside : ¬ (scratchRegion call.cpu).Contains p) :
    (afterSnapshots call.cpu).mem.read p = call.cpu.mem.read p := by
  have view := captured_fields base call.cpu call.live call.entry
  have snapshotValid : (snapshotRegion call.cpu).Valid := by
    rw [snapshot_slice]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change 56 + 64 ≤ 240; decide)
  have noSnapshot : ¬ (snapshotRegion call.cpu).Contains p := by
    intro hit
    rw [snapshot_slice] at hit
    exact outside (regionSlice_inside _ _ _ call.scratch.extent (by change 56 + 64 ≤ 240; decide) p hit)
  have saveValid : (saveRegion call.cpu).Valid := by
    rw [save_slice]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change 192 + 48 ≤ 240; decide)
  have noSave : ¬ (saveRegion call.cpu).Contains p := by
    intro hit
    rw [save_slice] at hit
    exact outside (regionSlice_inside _ _ _ call.scratch.extent (by change 192 + 48 ≤ 240; decide) p hit)
  have away (i : Nat) (within : i < 8) :
      8 ≤ (p - ((captured call.cpu).regs.get .rsp + BitVec.ofNat 64 (0 + 8 * i))).toNat := by
    let lane := regionSlice (snapshotRegion call.cpu) (8 * i) 8
    have laneValid : lane.Valid :=
      regionSlice_valid _ _ _ snapshotValid (by change 8 * i + 8 ≤ 64; omega)
    have laneOut : ¬ lane.Contains p := by
      intro hit
      exact noSnapshot (regionSlice_inside _ _ _ snapshotValid (by change 8 * i + 8 ≤ 64; omega) p hit)
    rw [view.stack, Nat.zero_add]
    exact caller_outside_delta lane laneValid p laneOut
  have frame := snapshotWords_frame (captured call.cpu) .rdi 0 8 view.alive p away
  rw [← same_snapshot_instructions] at frame
  have retained : (afterSnapshots call.cpu).mem.read p = (captured call.cpu).mem.read p := by
    simpa only [byteView_read] using read8_of_cell p frame
  exact retained.trans (captured_outside_frame call.cpu view p (caller_outside_delta _ saveValid p noSave))

theorem Invocation.before_first_outside {base : Val} (call : Invocation base) (p : Val)
    (outside : ¬ (scratchRegion call.cpu).Contains p) :
    (beforeFirst call.cpu).mem.read p = call.cpu.mem.read p := by
  rw [call.first_arguments.2.2.2.2.2.2.2.2.1]
  exact call.snapshot_outside p outside

end Crypto.Ed25519.ScalarReduce.X86_64
