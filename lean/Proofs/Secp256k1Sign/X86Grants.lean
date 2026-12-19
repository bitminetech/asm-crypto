import Proofs.Secp256k1ECDH.X86Prefix
import Proofs.Secp256k1Sign.X86Replay
import Proofs.Secp256k1ECDH.X86EntryReplay

namespace Crypto.Secp256k1.Sign.X86_64

open ECDH.X86_64 (DataGrants data_grants_append observes parentTrace combine)
open Crypto.P256.PointLoad.X86_64 (copyInput copy_input)
open Crypto.Poly1305.X86_64 (dataEvents dataEvents_append push_observations CodeAuthority)
open SignImage.X86_64 (instructions)
open Crypto.Secp256k1.PublicKey (orderWords valid)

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

set_option maxRecDepth 25000
set_option maxHeartbeats 3300000

theorem save_data (s : Cpu) (live : s.ms = none) :
    dataEvents saveCode s = some (pushData saveSlots (s.regs.get .rsp)) := by
  unfold saveCode Crypto.Poly1305.X86_64.callerEnter
  rw [dataEvents_append, push_observations _ _ live]
  rfl

theorem save_grants {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) : DataGrants a saveCode s := by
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
      (frame s).base + BitVec.ofNat 64 (1016 + (8 * (5 - n) + j)) := by
    unfold spills Crypto.HMACSHA256.regionSlice
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rw [location]
  exact c.stackWrite.grant _ (caller_region_contains_offset _ c.stackWrite.valid _ (by
    change 1016 + (8 * (5 - n) + j) < 1064
    omega))

private theorem input_word_grants {base : Val} {a : Authority} {s t : Cpu} (c : Initial base a s)
    (ptr : t.regs.get .r12 = s.regs.get .rdi) (r : GPR) (off width : Nat) (fits : off + 8 ≤ 32) :
    DataGrants a (loadLimb .key r (BitVec.ofNat 64 off) width) t := by
  have rule : observes t (loadWord r .r12 (BitVec.ofNat 64 off) width) =
      some [readWord (t.regs.get .r12 + BitVec.ofNat 64 off)] := by
    simp [observes, loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, readWord]
  have off0 : Source.key.off + BitVec.ofNat 64 off = BitVec.ofNat 64 off := by simp [Source.off]
  rw [loadLimb, off0]
  refine ⟨⟨_, rule, ?_⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro access inside
  obtain rfl := List.mem_singleton.mp inside
  rw [ptr]
  exact permits_read c.inputRead _ 8 fits

theorem input_grants {base : Val} {a : Authority} {s t : Cpu} (c : Initial base a s)
    (live : t.ms = none) (p : t.regs.get .r12 = s.regs.get .rdi) : DataGrants a (loadInput .key) t := by
  let h := loaded .key t .r11 0 4
  let m := loaded .key h .r10 8 5
  let l := loaded .key m .r9 16 5
  have hLive : h.ms = none := live
  have mLive : m.ms = none := live
  have hp : h.regs.get .r12 = s.regs.get .rdi := by simp [h, loaded, Source.address, Source.base, Source.off, Regs.get_set_ne, p]
  have mp : m.regs.get .r12 = s.regs.get .rdi := by simp [m, loaded, Source.address, Source.base, Source.off, Regs.get_set_ne, hp]
  have lp : l.regs.get .r12 = s.regs.get .rdi := by simp [l, loaded, Source.address, Source.base, Source.off, Regs.get_set_ne, mp]
  simp only [loadInput, Source.width, Source.first, data_grants_append, execute_append]
  rw [show execute (loadLimb .key .r11 0 4) t = h from load_limb .key t .r11 0 4 live]
  rw [show execute (loadLimb .key .r10 8 5) h = m from load_limb .key h .r10 8 5 hLive]
  rw [show execute (loadLimb .key .r9 16 5) m = l from load_limb .key m .r9 16 5 mLive]
  exact ⟨⟨⟨input_word_grants c p .r11 0 4 (by decide), input_word_grants c hp .r10 8 5 (by decide)⟩,
    input_word_grants c mp .r9 16 5 (by decide)⟩, input_word_grants c lp .r8 24 5 (by decide)⟩

theorem restore_grants {base : Val} {a : Authority} {s t : Cpu} (c : Initial base a s)
    (live : t.ms = none) (stack : t.regs.get .rsp = s.regs.get .rsp - 1064#64) : DataGrants a restoreCode t := by
  apply DataGrants.of_legacy (by decide +kernel)
  have restoredAt : t.regs.get .rsp + 1016#64 = (spills s).base := by rw [stack, spills_base]; bv_omega
  have events := return_observations t 1016#64 7 live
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
  · have fits : 1016 + 8 * i + 8 ≤ (frame s).bytes := by change 1016 + 8 * i + 8 ≤ 1064; omega
    have addr : (spills s).base + BitVec.ofNat 64 (8 * i) =
        (frame s).base + BitVec.ofNat 64 (1016 + 8 * i) := by
      unfold spills Crypto.HMACSHA256.regionSlice
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact permits_read c.stackRead _ 8 fits

private theorem word_read {base : Val} {a : Authority} {s t : Cpu} (c : Initial base a s)
    (arrived : t.regs.get .r15 = (orderPool base).base)
    (live : t.ms = none) (carried : Bool) (r : GPR) (off : Nat) (fits : off + 8 ≤ 32) :
    DataGrants a (compareWord carried r (BitVec.ofNat 64 off)) t := by
  have move : X86.step ⟨.mov .q (.reg .rax) (.reg r), 3⟩ t = copyInput t r := copy_input t r live
  have read : observes (copyInput t r)
      ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.mem (fromReg .r15 (BitVec.ofNat 64 off))),
        if carried then 4 else 3⟩ = some [readWord (t.regs.get .r15 + BitVec.ofNat 64 off)] := by
    cases carried <;> simp [observes, copyInput, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, readWord]
  simp only [compareWord, DataGrants, move]
  refine ⟨⟨[], rfl, by simp⟩, ⟨_, read, ?_⟩, trivial⟩
  intro acc here
  obtain rfl := List.mem_singleton.mp here
  rw [arrived]
  exact permits_read c.tableRead _ 8 fits

theorem gate_grants {base : Val} {a : Authority} {s p : Cpu} (c : Initial base a s)
    (table : p.regs.get .r15 = (orderPool base).base) (live : p.ms = none) :
    DataGrants a gate p := by
  let a0 := execute (compareWord false .r8 0) p
  let a1 := execute (compareWord true .r9 8) a0
  let a2 := execute (compareWord true .r10 16) a1
  have one : WordComparison false .r8 0 p a0 := word_compare false .r8 0 p live
  have two : WordComparison true .r9 8 a0 a1 := word_compare true .r9 8 a0 one.live
  have three : WordComparison true .r10 16 a1 a2 := word_compare true .r10 16 a1 two.live
  have p0 : a0.regs.get .r15 = (orderPool base).base := (one.saved _ (by decide)).trans table
  have p1 : a1.regs.get .r15 = (orderPool base).base := (two.saved _ (by decide)).trans p0
  have p2 : a2.regs.get .r15 = (orderPool base).base := (three.saved _ (by decide)).trans p1
  have all : DataGrants a compareModulus p := by
    simp only [compareModulus, data_grants_append, execute_append]
    change ((DataGrants a (compareWord false .r8 0) p ∧ DataGrants a (compareWord true .r9 8) a0) ∧
      DataGrants a (compareWord true .r10 16) a1) ∧ DataGrants a (compareWord true .r11 24) a2
    exact ⟨⟨⟨word_read c table live false .r8 0 (by decide), word_read c p0 one.live true .r9 8 (by decide)⟩,
      word_read c p1 two.live true .r10 16 (by decide)⟩, word_read c p2 three.live true .r11 24 (by decide)⟩

  have tail (q : Cpu) : DataGrants a ([borrowMask] ++ combine ++ finish) q := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
      ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have shape : gate = compareModulus ++ ([borrowMask] ++ combine ++ finish) := by
    simp only [gate, List.append_assoc]
  rw [shape, data_grants_append]
  exact ⟨all, tail _⟩

attribute [local irreducible] execute

theorem entry_grants {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) :
    DataGrants a prefixCode s := by
  have ptr := pointed_effect c
  have read := read_input .key (pointed s) ptr.live
  have pointer : DataGrants a pointers (framed s) :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have key := input_grants c ptr.live ptr.key
  have test := gate_grants c ((read.saved .r15 (by decide) (by decide) (by decide)
    (by decide)).trans ptr.table) read.live
  unfold pointed framed at key test
  unfold framed at pointer
  simp only [prefixCode, data_grants_append, execute_append]
  exact ⟨⟨⟨save_grants c, pointer⟩, key⟩, test⟩

structure BoundCode (os : SignImage.X86_64.System) (base : Val) (a : Authority) (s : Cpu) : Prop where
  loaded : Crypto.X86_64.FieldReplay.loaded (instructions os) base s
  rights : CodeAuthority (instructions os) base a

theorem entry_replay {os base a s} (c : Initial base a s) (h : BoundCode os base a s) :
    LinkedReplay (family os base) a s (parentTrace prefixCode s) (tested s) := by
  have pc : s.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  unfold tested
  exact fragment_replay (prefix_checked os) pc h.loaded h.rights (entry_grants c) (decision c).live

theorem rejected_replay {os base a s} (c : Initial base a s) (h : BoundCode os base a s)
    (bad : valid (inputValue s) = false) :
    LinkedReplay (family os base) a s (parentTrace prefixCode s ++ parentTrace restoreCode (tested s))
      (rejected s) ∧ Rejected s (rejected s) := by
  have front := entry_replay c h
  obtain ⟨pc, result⟩ := rejected_returns c bad
  have image := front.keeps_code ⟨h.rights.code, h.rights.separate⟩ h.loaded
  have check := decision c
  have endPath := fragment_replay (closing_checked os) pc image h.rights
    (restore_grants c check.live check.stack) result.live
  exact ⟨front.append endPath, result⟩

theorem linked_rejected_pair {os base a b s t} (c : Initial base a s) (d : Initial base b t)
    (hs : BoundCode os base a s) (ht : BoundCode os base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (key : s.regs.get .rdi = t.regs.get .rdi)
    (badS : valid (inputValue s) = false) (badT : valid (inputValue t) = false) :
    ∃ events, LinkedReplay (family os base) a s events (rejected s) ∧
      LinkedReplay (family os base) b t events (rejected t) ∧
      events.length ≤ 1024 ∧ Rejected s (rejected s) ∧ Rejected t (rejected t) := by
  obtain ⟨left, rs⟩ := rejected_replay c hs badS
  obtain ⟨right, rt⟩ := rejected_replay d ht badT
  rw [← (rejected_pair c d sp key badS badT).1] at right
  exact ⟨_, left, right, by rw [List.length_append,ECDH.X86_64.parent_trace_length,ECDH.X86_64.parent_trace_length]; decide +kernel, rs, rt⟩

end Crypto.Secp256k1.Sign.X86_64
