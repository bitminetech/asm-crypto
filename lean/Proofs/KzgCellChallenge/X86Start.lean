import Proofs.KzgCellChallenge.X86PreparedWords
import Proofs.KzgCellChallenge.X86PreparePath
import Proofs.KzgCellChallenge.X86CommitLoop

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (platformState)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X86_64.Linked (LinkedReplay)

theorem initial_loop {image : Image} {base : Val} (c : Invocation image base) {events}
    (path : LinkedReplay (family image base) c.authority c.cpu events (seeded c.cpu)) :
    CommitmentLoop c 0 (seeded c.cpu) := by
  let h := headerStart c.cpu
  let w := fullHeader c.cpu
  let s := seeded c.cpu
  have st := metadata_state c
  have hw (r : GPR) (ne : GPR.rax ≠ r) : w.regs.get r = h.regs.get r := by
    simp only [w, h, fullHeader, domainCounts, fixedHeader, fixedDomain, Regs.get_set_ne _ _ _ _ ne]
  have live : w.ms = none := st.live
  have effect := seed_effect w live
  have pc : w.rip = base + 145#64 := by
    change h.rip + 54#64 + 22#64 = _
    rw [show h.rip = _ from metadata_pc c, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have atHead : s.rip = base + 153#64 := by
    rw [show s.rip = w.rip + 8#64 from effect.1, pc, BitVec.add_assoc]
    rfl
  have keep (r : GPR) (ax : GPR.rax ≠ r) (di : GPR.rdi ≠ r) (idx : GPR.r15 ≠ r) :
      s.regs.get r = h.regs.get r := by
    rw [show s.regs = _ from effect.2.2.2.1, Regs.get_set_ne _ _ _ _ idx,
      Regs.get_set_ne _ _ _ _ di, hw r ax]
  have df : s.flags.df = false := (congrArg (fun p => p.2.2.2.2.2)
    (show platformState s = platformState c.cpu from path.keeps_platform)).trans c.direction
  have dst : s.regs.get .rdi = commitmentDest c 0 := by
    rw [show s.regs = _ from effect.2.2.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.r15 ≠ .rdi),
      Regs.get_set_same, hw _ (by decide), st.work]
    rfl
  exact ⟨effect.2.1.symm ▸ header_view c, atHead, effect.2.2.1, df,
    by rw [show s.regs = _ from effect.2.2.2.1, Regs.get_set_same],
    (keep _ (by decide) (by decide) (by decide)).trans st.commitments,
    (keep _ (by decide) (by decide) (by decide)).trans st.entries, dst,
    (keep _ (by decide) (by decide) (by decide)).trans st.request,
    (keep _ (by decide) (by decide) (by decide)).trans st.result,
    (keep _ (by decide) (by decide) (by decide)).trans st.work,
    (keep _ (by decide) (by decide) (by decide)).trans st.stack, fun _ impossible => (Nat.not_lt_zero _ impossible).elim⟩

theorem seeded_memory {image : Image} {base : Val} (c : Invocation image base) :
    (seeded c.cpu).mem = (fullHeader c.cpu).mem :=
  (seed_effect (fullHeader c.cpu) (metadata_state c).live).2.1

private theorem argument_memory (s : Cpu) (live : s.ms = none) :
    (run arguments s).mem = s.mem := by
  rw [arguments_effect s live]
  rfl

theorem sized_memory {image : Image} {base : Val} (c : Invocation image base) :
    (sized c.cpu).mem = (framed c.cpu).mem := by
  have live : (framed c.cpu).ms = none := (Crypto.HMACSHA256.X86_64.entered_frame_live .key c.cpu).trans c.live
  have args : (countLoaded c.cpu).mem = (framed c.cpu).mem := argument_memory (framed c.cpu) live
  exact (arithmetic (countLoaded c.cpu) (counts_loaded c).live).mem.trans args

attribute [local irreducible] headerStart sized fullHeader framed seeded

theorem metadata_outside {image : Image} {base : Val} (c : Invocation image base) (p : Val)
    (away : ¬(c.args.work (c.cpu.regs.get .rdx)).Contains p) :
    (headerStart c.cpu).mem.read p = (sized c.cpu).mem.read p := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  let count := BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size)
  let input := BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size)
  have noPart (off len : Nat) (fits : off + len ≤ work.bytes) : ¬(regionSlice work off len).Contains p :=
    fun hit => away (regionSlice_inside _ _ _ (work_valid c) fits _ hit)
  have room (off : Nat) (fits : off + 8 ≤ 72) : off + 8 ≤ work.bytes :=
    fits.trans (work_header_room c)
  have first := (sized_args c).view.writeWord (work_member c) 16 (room _ (by decide)) count
  have second := first.1.writeWord (work_member c) 0 (room _ (by decide)) input
  have third := second.1.writeWord (work_member c) 8 (room _ (by decide)) 24#64
  have saved := (third.2 _ (noPart 8 8 (room _ (by decide)))).trans
    ((second.2 _ (noPart 0 8 (room _ (by decide)))).trans (first.2 _ (noPart 16 8 (room _ (by decide)))))
  simp only [BitVec.add_zero] at saved
  have metadata := metadata_memory c
  dsimp only at metadata
  exact (congrArg (fun m => m.read p) metadata).trans saved

theorem prepare_outside {image : Image} {base : Val} (c : Invocation image base) (p : Val)
    (away : ¬(c.args.work (c.cpu.regs.get .rdx)).Contains p) :
    (seeded c.cpu).mem.read p = (framed c.cpu).mem.read p := by
  have noHeader : ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) 24 48).Contains p :=
    fun hit => away (regionSlice_inside _ _ _ (work_valid c) (work_header_room c) _ hit)
  have stable := read8_of_cell _ (header_frame c p noHeader)
  rw [Crypto.X86_64.byteView_read, Crypto.X86_64.byteView_read] at stable
  exact (congrArg (fun m => m.read p) (seeded_memory c)).trans
    (stable.trans ((metadata_outside c p away).trans (congrArg (fun m => m.read p) (sized_memory c))))

end Crypto.Kzg.CellChallenge.X86_64
