import Proofs.BlsSkToPk.RISCVPrepareReplay

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (Op observations execute)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSkToPk.Image (riscvInstructions)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def prepareTrace (s : CPU) :=
  generatorTrace s ++ oneTrace (generatorDone s) ++ observations mulArgs (oneDone (generatorDone s))

structure Starts (entry s : CPU) : Prop where
  pc : s.pc = entry.pc+42#64
  placement : Placement (s.reg 2#5) (entry.pc+25648#64) (entry.pc+25216#64)

theorem Starts.after {entry s : CPU} (h : Starts entry s) :
    (generatorDone s).reg 2#5 = s.reg 2#5 ∧ (generatorDone s).pc = entry.pc+76#64 ∧
    (oneDone (generatorDone s)).pc = entry.pc+112#64 := by
  have c := h.placement
  have a := c.part 32 96 (by decide) (by decide)
  have b := c.part 128 48 (by decide) (by decide)
  obtain ⟨_,sp,pc,_⟩ := generator_done s entry.pc h.pc c.generator a.1
    (fun p hit => c.awayGenerator p ⟨a.2 p hit.1,hit.2⟩)
  obtain ⟨_,_,last,_⟩ := one_done (generatorDone s) entry.pc pc c.oneValid
    (by rw [sp];exact b.1) (by rw [sp]; exact fun p hit => c.awayOne p ⟨b.2 p hit.1,hit.2⟩)
  exact ⟨sp,pc,last⟩

theorem prepare_path {entry s : CPU} (h : Starts entry s)
    (code : Loaded (imagesAt entry) s.mem) (exec : CodeGrants riscvInstructions entry.pc s)
    (xy : WordGrants s (entry.pc+25648#64) (s.reg 2#5+32#64) 12)
    (z : WordGrants s (entry.pc+25216#64) (s.reg 2#5+128#64) 6) :
    Replay (imagesAt entry) s (prepareTrace s) (prepared s) := by
  obtain ⟨sp,pc,last⟩ := h.after
  have first := generator_path h.pc code exec xy
  have second := one_path pc (first.keeps_code code) (rights_after first exec) (by rw [sp];exact z.after first)
  have both := first.append second
  have tail := fragment_replay (fragments entry).2.2.2.2.2.2.2.1 last (both.keeps_code code)
    (rights_after both exec) (mulArgs_events _).1
  exact both.append tail

theorem prepare_public {a b s t : CPU} (h : Starts a s) (g : Starts b t)
    (pc : a.pc = b.pc) (sp : s.reg 2#5 = t.reg 2#5) : prepareTrace s = prepareTrace t := by
  obtain ⟨x,y,z⟩ := h.after
  obtain ⟨u,v,w⟩ := g.after
  rw [prepareTrace,prepareTrace,generator_public (by rw [h.pc,g.pc,pc]) sp,
    one_public (s := generatorDone s) (t := generatorDone t) (by rw [y,v,pc]) (by rw [x,u,sp]),(mulArgs_events _).2,(mulArgs_events _).2,z,w,pc]

end Crypto.BlsSkToPk.RISCV64
