import Proofs.KzgCellChallenge.X86Frame
import Proofs.KzgCellChallenge.X86DomainState

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.Challenge.X86_64 (lea_q)
open Crypto.HMACSHA256.X86_64 (entered_frame_pc entered_frame_live entered_frame_register saveCode)

private theorem seed_ready {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (pc : s.rip = base + 145#64) (live : s.ms = none) : Ready c.authority s seedCode := by
  let lea : Instr := ⟨.lea .q .rdi {base := some .r12, disp := 72#64}, 5⟩
  let xor : Instr := ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩
  have effect : step lea s = {s with regs := s.regs.set .rdi (s.regs.get .r12 + 72#64), rip := s.rip + 5#64} := by
    simp [lea, lea_q, live, Ea.addr, Ea.offset]
  have next : (step lea s).rip = base + 150#64 := by rw [effect, pc, BitVec.add_assoc]; rfl
  have active : (step lea s).ms = none := (congrArg Cpu.ms effect).trans live
  change Ready c.authority s [lea, xor]
  exact ready_none c (off := 145) pc (by decide) live rfl
    (ready_none c (off := 150) next (by decide) active rfl trivial)

def prepareEvents (s : Cpu) :=
  eventsFor (saveCode .key) s ++ eventsFor arguments (framed s) ++ eventsFor countCode (countLoaded s) ++
  eventsFor countStores (sized s) ++ eventsFor (domainCode.take 8) (headerStart s) ++
  eventsFor (domainCode.drop 8) (fixedHeader s) ++ eventsFor seedCode (fullHeader s)

theorem prepare_path {image : Image} {base : Val} (c : Invocation image base) :
    ∃ events, LinkedReplay (family image base) c.authority c.cpu events (seeded c.cpu) ∧ events = prepareEvents c.cpu := by
  let f := framed c.cpu
  let a := countLoaded c.cpu
  let l := sized c.cpu
  let h := headerStart c.cpu
  let v := fixedHeader c.cpu
  let w := fullHeader c.cpu
  obtain ⟨_, pre, prologueEvents⟩ := frame_path c
  have eq := exact_entry image
  have code := c.wrapper_authority
  have pF : f.rip = base + 14#64 := (entered_frame_pc .key c.cpu).trans (by rw [c.pc]; rfl)
  have lF : f.ms = none := (entered_frame_live .key c.cpu).trans c.live
  have rF : f.regs.get .rsi = c.request.base :=
    (entered_frame_register .key c.cpu .rsi (by decide)).trans c.requestAddress
  obtain ⟨_, pa, _, shapeA⟩ := replay_sequence eq.2.1 pF code (pre.keeps_code code c.loaded) (arguments_ready c pF lF rF)
  have pA : a.rip = base + 31#64 := by
    change (run arguments f).rip = _
    rw [arguments_effect f lF]
    change f.rip + 17#64 = _
    rw [pF, BitVec.add_assoc]
    rfl
  have ar := counts_loaded c
  obtain ⟨_, pl, _, shapeL⟩ := replay_sequence eq.2.2.1 pA code ((pre.append pa).keeps_code code c.loaded)
    (count_ready c pA ar.live)
  have pL : l.rip = base + 47#64 := by
    change (run countCode a).rip = _
    rw [(arithmetic a ar.live).pc, pA, BitVec.add_assoc]
    rfl
  have lr := sized_args c
  have pathL := (pre.append pa).append pl
  obtain ⟨_, ph, _, shapeH⟩ := replay_sequence eq.2.2.2.1 pL code (pathL.keeps_code code c.loaded)
    (stores_ready c ⟨pL, lr.live, lr.work⟩)
  have pH := metadata_pc c
  have hr := metadata_state c
  have pathH := pathL.append ph
  obtain ⟨_, rawV, _, shapeV⟩ := replay_sequence eq.2.2.2.2.1 pH code (pathH.keeps_code code c.loaded)
    (fixed_ready c ⟨pH, hr.live, hr.work⟩)
  have pathV := pathH.append (prefix_fixed h hr.live ▸ rawV)
  have pV : v.rip = base + 123#64 := by
    change h.rip + 54#64 = _
    rw [pH, BitVec.add_assoc]
    rfl
  have rV : v.regs.get .r12 = c.cpu.regs.get .rdx := by
    change (h.regs.set .rax 0x4000000000000000#64).get .r12 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)]
    exact hr.work
  obtain ⟨_, rawW, _, shapeW⟩ := replay_sequence eq.2.2.2.2.2.1 pV code (pathV.keeps_code code c.loaded)
    (domain_counts_ready c ⟨pV, hr.live, rV⟩)
  have pathW := pathV.append (prefix_counts v hr.live ▸ rawW)
  have pW : w.rip = base + 145#64 := by
    change v.rip + 22#64 = _
    rw [pV, BitVec.add_assoc]
    rfl
  obtain ⟨_, endPath, _, shapeS⟩ := replay_sequence eq.2.2.2.2.2.2 pW code (pathW.keeps_code code c.loaded)
    (seed_ready c pW hr.live)
  exact ⟨_, pathW.append endPath, by
    unfold prepareEvents
    rw [prologueEvents, shapeA, shapeL, shapeH, shapeV, shapeW, shapeS]⟩

end Crypto.Kzg.CellChallenge.X86_64
