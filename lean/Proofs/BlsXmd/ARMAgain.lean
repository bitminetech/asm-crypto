import Proofs.BlsXmd.ARMOutput

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

open Crypto.Poly1305.ARM64 (run_append)

theorem Stable.xorRights (h : Stable p s) : XorRights s := by
  have cap := p.bound
  have valid := p.window.valid
  have read := h.rights.load valid (fun q g => .inr (p.window.workHeld q g))
  have write := h.rights.store valid p.window.workHeld
  constructor
  · intro j hj
    constructor
    · rw [h.work]
      change s.mem.canRead (addr p.buf (8*j)) 8 = true
      rw [p.buf_plus]
      exact read _ 8 (by omega)
    · rw [h.work,← show BitVec.ofNat 64 32 = (32 : Address) by rfl,← BitVec.ofNat_add]
      change s.mem.canRead (addr p.buf (8*j+32)) 8 = true
      rw [p.buf_plus]
      exact read _ 8 (by omega)
    · rw [h.data]
      change s.mem.canWrite (addr p.data (8*j)) 8 = true
      rw [p.data_plus]
      exact write _ 8 (by omega)
  · intro j hj
    rw [h.work,h.data]
    have sep := regionSlices_disjoint p.work 8 64 368 32 valid (by decide) (by omega)
    exact caller_outside_delta _ (regionSlice_valid p.work 368 32 valid (by omega))
      _ (fun hit => sep _ ⟨part_byte valid 8 64 (by omega) j hj,hit⟩)

theorem mix_plain (h : XorRights s) (n : Nat) (small : n ≤ 4) :
    Plain s (runDecoded (mixCode n) s) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have prev := (mix_run h n (by omega)).1
    have ready := prev.ready h small
    rw [mixCode,run_append,xor_step _ _ ready]
    apply (ih (by omega)).trans
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem after_jump (s : CPU) (pc : Address) : Plain s (s.setPC pc) ∧
    (s.setPC pc).mem = s.mem ∧ (s.setPC pc).status = s.status ∧ (s.setPC pc).sp = s.sp ∧
    ∀ r, (s.setPC pc).readReg64 r = s.readReg64 r :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,fun _ => rfl⟩

theorem Stable.mixed (h : Stable p s) :
    Stable p (repeatState s) ∧ (repeatState s).readReg64 .x28 = s.readReg64 .x28 ∧
    Frame p s (repeatState s) ∧ Writes s.mem (repeatState s).mem (addr p.work.base 368) 32 := by
  have cap := p.bound
  have rights := incremented_rights h.xorRights
  have mix : Mixed (incremented s) (mixedState s) 4 := (mix_run rights 4 (by decide)).1
  have before : Plain s (incremented s) := ⟨rfl,rfl,rfl,rfl⟩
  have plain : Plain s (mixedState s) := before.trans (mix_plain rights 4 (by decide))
  obtain ⟨last,mem,live,sp,regs⟩ := after_jump (mixedState s) ((mixedState s).pc + (-192#64))
  have writes : Writes s.mem (repeatState s).mem (addr p.work.base 368) 32 := by
    rw [repeatState,mem,mix.mem]
    have dst : (incremented s).readReg64 .x26 = addr p.work.base 368 := h.data
    rw [dst]
    exact Writes.words _ _ _ 4
  refine ⟨?_,?_,(plain.trans last).work writes (by omega),writes⟩
  · unfold repeatState
    refine ⟨sp.trans (mix.stack.trans h.stack),live.trans (mix.live.trans h.live),?_,?_,?_,?_,
      h.rights.keep writes⟩
    · rw [regs,mix.other .x21 (by decide) (by decide)];exact h.len
    · rw [regs,mix.other .x22 (by decide) (by decide)];exact h.work
    · rw [regs,mix.other .x23 (by decide) (by decide)];exact h.output
    · rw [regs,mix.other .x26 (by decide) (by decide)];exact h.data

  · rw [repeatState,regs,mix.other .x28 (by decide) (by decide)]
    rfl

theorem Written.again (h : Written p s i) (pc : s.pc = p.nextPC i)
    (more : i+1 < rounds p.n) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (repeatEvents s) (repeatState s) ∧ Frame p s (repeatState s) ∧
    RoundStart p (repeatState s) (i+1) := by
  have g := h.stable
  have pos : s.pc = addr c.base 492 := by rw [pc,Plan.nextPC,if_pos more]
  obtain ⟨path,back⟩ := repeat_replay c.image g.xorRights pos loaded g.live
  have left : Holds s.mem (s.readReg64 .x22) p.seed := by rw [g.work];exact h.material.seed
  have right : Holds s.mem (s.readReg64 .x22+32#64) (sha (p.pre i)) := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc]
    exact h.digest
  obtain ⟨data,index⟩ := repeat_data g.xorRights p.seed p.suffix i p.seed_size left right h.counter
  obtain ⟨stable,eq,frame,w⟩ := g.mixed
  have cap := p.bound
  have fit : 368+32 ≤ p.work.bytes := by omega
  rw [g.data] at data
  exact ⟨local_path c path (checkStraightLine_permitted (loop_exact c.image).1),frame,
    ⟨stable,h.material.store w fit (by decide),h.output.store w fit,more,index,eq.trans h.position⟩,
    back,data⟩

#print axioms Stable.xorRights
#print axioms mix_plain
#print axioms after_jump
#print axioms Stable.mixed
#print axioms Written.again

end Crypto.BlsXmd.ARM64
