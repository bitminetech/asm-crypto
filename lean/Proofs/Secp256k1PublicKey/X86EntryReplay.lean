import Proofs.Secp256k1PublicKey.X86Replay
import Proofs.Secp256k1PublicKey.X86Rejected

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (pushData popData readWord writeWord return_observations
  data_grants_of_events loadWord localAccesses execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots)
open Crypto.P256.PointLoad.X86_64 (permits_read)
open Crypto.Secp256k1.PointMul.X86_64 (saveCode save_data)

set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

def ordinary (i : Instr) : Bool :=
  match i.op with
  | .setcc _ (.reg _ false) => false
  | .bin .test .b (.reg _ false) (.reg _ false) => false
  | _ => true

theorem ordinary_access (i : Instr) (s : Cpu) (h : ordinary i = true) : observes s i = localAccesses s i := by
  rcases i with ⟨code, size⟩
  unfold ordinary at h
  unfold observes
  split
  · rename_i cc r eq
    change code = _ at eq
    subst code
    cases h
  · rename_i l r eq
    change code = _ at eq
    subst code
    cases h
  · rfl

theorem DataGrants.of_legacy {a : Authority} {ops : List Instr} {s : Cpu}
    (regular : ops.all ordinary = true) (h : Crypto.Poly1305.X86_64.DataGrants a ops s) :
    DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨⟨events, obs, rights⟩, after⟩ := h
    obtain ⟨this, more⟩ := Bool.and_eq_true_iff.mp regular
    exact ⟨⟨events, (ordinary_access i s this).trans obs, rights⟩, ih more after⟩

private theorem save_grants {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s) : DataGrants a saveCode s := by
  apply DataGrants.of_legacy (by decide +kernel)
  apply data_grants_of_events (save_data s c.live)
  intro access belongs p hit
  have addresses :
      pushData saveSlots (s.regs.get .rsp) =
        (List.range 6).map (fun n => ⟨true, (spills s).base + BitVec.ofNat 64 (8 * (5 - n)), 8⟩) := by
    rw [spills_base, show List.range 6 = [0,1,2,3,4,5] by decide +kernel]
    simp [pushData, saveSlots, writeWord, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [addresses] at belongs
  obtain ⟨n, bounded, rfl⟩ := List.mem_map.mp belongs
  obtain ⟨j, within, rfl⟩ := hit
  have index := List.mem_range.mp bounded
  change j < 8 at within
  have location : (spills s).base + BitVec.ofNat 64 (8 * (5 - n)) + BitVec.ofNat 64 j =
      (frame s).base + BitVec.ofNat 64 (1216 + (8 * (5 - n) + j)) := by
    unfold spills Crypto.HMACSHA256.regionSlice
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rw [location]
  exact c.stackWrite.grant _ (caller_region_contains_offset _ c.stackWrite.valid _ (by
    change 1216 + (8 * (5 - n) + j) < 1264
    omega))

private theorem input_word_grants {base : Val} {a : Authority} {s t : Cpu} (c : Entry base a s)
    (ptr : t.regs.get .rbx = s.regs.get .rdi) (r : GPR) (off width : Nat) (fits : off + 8 ≤ 32) :
    DataGrants a (loadLimb r (BitVec.ofNat 64 off) width) t := by
  have rule : observes t (loadWord r .rbx (BitVec.ofNat 64 off) width) =
      some [readWord (t.regs.get .rbx + BitVec.ofNat 64 off)] := by
    simp [observes, loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, readWord]
  refine ⟨⟨_, rule, ?_⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro access inside
  obtain rfl := List.mem_singleton.mp inside
  rw [ptr]
  exact permits_read c.inputRead _ 8 fits

private theorem input_grants {base : Val} {a : Authority} {s t : Cpu} (c : Entry base a s)
    (live : t.ms = none) (p : t.regs.get .rbx = s.regs.get .rdi) : DataGrants a loadKey t := by
  let h := loadedLimb t .r11 0 3
  let m := loadedLimb h .r10 8 4
  let l := loadedLimb m .r9 16 4
  have hLive : h.ms = none := live
  have mLive : m.ms = none := live
  have hp : h.regs.get .rbx = s.regs.get .rdi := by simp [h, loadedLimb, Regs.get_set_ne, p]
  have mp : m.regs.get .rbx = s.regs.get .rdi := by simp [m, loadedLimb, Regs.get_set_ne, hp]
  have lp : l.regs.get .rbx = s.regs.get .rdi := by simp [l, loadedLimb, Regs.get_set_ne, mp]
  simp only [loadKey, data_grants_append, execute_append]
  rw [show execute (loadLimb .r11 0 3) t = h from load_limb t .r11 0 3 live]
  rw [show execute (loadLimb .r10 8 4) h = m from load_limb h .r10 8 4 hLive]
  rw [show execute (loadLimb .r9 16 4) m = l from load_limb m .r9 16 4 mLive]
  exact ⟨⟨⟨input_word_grants c p .r11 0 3 (by decide), input_word_grants c hp .r10 8 4 (by decide)⟩,
    input_word_grants c mp .r9 16 4 (by decide)⟩, input_word_grants c lp .r8 24 4 (by decide)⟩

theorem entry_grants {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s) : DataGrants a openingCode s := by
  have frame := framed_effect s c.live
  have ptr : FixedPointers (framed s) (pointed s) := pointer_effect (framed s) frame.live
  have arg : (pointed s).regs.get .rbx = s.regs.get .rdi := by rw [ptr.input, frame.regs, Regs.get_set_ne _ _ _ _ (by decide)]
  have moves : DataGrants a pointerCode (framed s) := ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  rw [openingCode, data_grants_append, data_grants_append, execute_append]
  exact ⟨⟨save_grants c, moves⟩, input_grants c ptr.live arg⟩

theorem entry_replay {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s) :
    LinkedReplay (family base) a s (parentTrace openingCode s) (entered s) := by
  have verified : checkFragment 0 openingCode = true := by decide +kernel
  have native : execute openingCode s = entered s := by simp only [openingCode, execute_append, entered, pointed, framed]
  rw [← native]
  have pc : s.rip = base + BitVec.ofNat 64 0 := by
    change s.rip = base + 0#64
    rw [BitVec.add_zero, c.pc]
  exact fragment_replay verified pc (c.code .main) (c.executable .main) (entry_grants c)
    (native.symm ▸ (enter_native c).live)

theorem restore_grants {base : Val} {a : Authority} {s t : Cpu} (c : Entry base a s)
    (live : t.ms = none) (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) : DataGrants a restoreCode t := by
  apply DataGrants.of_legacy (by decide +kernel)
  have restoredAt : t.regs.get .rsp + 296#64 = (spills s).base := by rw [stack, spills_base]; bv_omega
  have events := return_observations t 296#64 7 live
  change Crypto.Poly1305.X86_64.dataEvents restoreCode t = _ at events
  rw [restoredAt] at events
  apply data_grants_of_events events
  intro access inside
  have addresses :
      popData returnSlots (spills s).base = (List.range 7).map
        (fun i => readWord ((spills s).base + BitVec.ofNat 64 (8 * i))) := by
    rw [show List.range 7 = [0,1,2,3,4,5,6] by decide +kernel]
    simp [popData, returnSlots, BitVec.add_assoc]
  rw [addresses] at inside
  obtain ⟨i, fit, rfl⟩ := List.mem_map.mp inside
  have bound := List.mem_range.mp fit
  by_cases ra : i = 6
  · subst i
    have addr : (spills s).base + BitVec.ofNat 64 (8 * 6) = (returnSlot s).base := by
      rw [spills_base]
      change s.regs.get .rsp - 48#64 + 48#64 = s.regs.get .rsp
      exact BitVec.sub_add_cancel _ _
    rw [addr]
    simpa only [readWord, BitVec.add_zero] using permits_read c.returnRead 0 8 (by change 8 ≤ 8; decide)
  · have fits : 1216 + 8 * i + 8 ≤ (frame s).bytes := by change 1216 + 8 * i + 8 ≤ 1264; omega
    have addr : (spills s).base + BitVec.ofNat 64 (8 * i) =
        (frame s).base + BitVec.ofNat 64 (1216 + 8 * i) := by
      unfold spills Crypto.HMACSHA256.regionSlice
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact permits_read c.stackRead _ 8 fits

end Crypto.Secp256k1.PublicKey.X86_64
