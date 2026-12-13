import Proofs.Ed25519Verify.RISCV64ParcelSequence
import Proofs.Ed25519FePow.RISCV64Equal

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode powerOutputCode)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.FePow.RISCV64
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def PowerParcel (base p : Addr) : Prop :=
  ParcelStart instructions base p ∨
    ParcelStart Crypto.Ed25519.FeMul.RISCV64.instructions (base + 400#64) p

def FetchSites (site : Addr → Prop) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ p w, e.head? = some (.fetch p w) → site p

theorem FetchSites.append {s a b} (ha : FetchSites s a) (hb : FetchSites s b) :
    FetchSites s (a ++ b) := fun e seen p w h => (List.mem_append.mp seen).elim
      (fun hl => ha e hl p w h) (fun hr => hb e hr p w h)

theorem FetchSites.map {s t a} (h : FetchSites s a) (maps : ∀ p, s p → t p) :
    FetchSites t a := fun e seen p w he => maps p (h e seen p w he)

theorem singleton_site {site pc} {width : Nat} {tail : List Access} (h : site pc) :
    FetchSites site [(.fetch pc width :: tail)] := by
  intro e seen p w head
  rw [List.mem_singleton] at seen
  subst e
  cases head
  exact h

private theorem chunk_site (idx offset : Nat) (good : idx < instructions.length)
    (place : byteLength (instructions.take idx) = offset) (base : Addr) :
    PowerParcel base (base + BitVec.ofNat 64 offset) := by
  left
  cases h : instructions.drop idx with
  | nil =>
    have len := List.length_drop (l := instructions) (i := idx)
    rw [h] at len
    simp only [List.length_nil] at len
    omega
  | cons chunk tail =>
    exact ⟨instructions.take idx, chunk, tail, by
      rw [← h, List.take_append_drop], by rw [place]⟩

private theorem mul_args_sites {base : Addr} {s : CPU} (square : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (mulArgPC square)) :
    FetchSites (PowerParcel base) (childEvents square s) := by
  unfold childEvents
  apply FetchSites.append
  · apply FetchSites.map (t := PowerParcel base) (s := ParcelStart instructions base) _ (fun _ h => .inl h)
    apply window_parcels (if square then 30 else 41)
    · have offset : byteLength (instructions.take (if square then 30 else 41)) = mulArgPC square := by
        cases square <;> decide +kernel
      rwa [offset]
    · cases square <;> unfold inSequence <;> decide +kernel
  · apply FetchSites.map (t := PowerParcel base) (s := ParcelStart Crypto.Ed25519.FeMul.RISCV64.instructions (base + 400#64))
      _ (fun _ h => .inr h)
    apply window_parcels 0
    · rw [(mulEntry_arguments square s).pc, pc, BitVec.add_assoc]
      have left : BitVec.ofNat 64 (mulArgPC square) + (if square then 330#64 else 296#64) = 400#64 := by
        cases square <;> decide +kernel
      have right : BitVec.ofNat 64 (byteLength (Crypto.Ed25519.FeMul.RISCV64.instructions.take 0)) = 0#64 := by rfl
      rw [left, right, BitVec.add_zero]
    · unfold inSequence
      decide +kernel

private theorem probe_sites {base : Addr} {s : CPU} (pc : s.pc = base + 80#64) :
    FetchSites (PowerParcel base) (probeEvents s) := by
  intro e he p w head
  rw [probeEvents] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases head
  · rw [pc]; exact chunk_site 34 80 (by decide +kernel) (by decide +kernel) base
  · rw [pc, BitVec.add_assoc]; exact chunk_site 35 84 (by decide +kernel) (by decide +kernel) base
  · rw [pc, BitVec.add_assoc]; exact chunk_site 36 86 (by decide +kernel) (by decide +kernel) base
  · rw [pc, BitVec.add_assoc]; exact chunk_site 37 88 (by decide +kernel) (by decide +kernel) base
  · rw [pc, BitVec.add_assoc]; exact chunk_site 38 92 (by decide +kernel) (by decide +kernel) base
  · rw [pc, BitVec.add_assoc]; exact chunk_site 39 96 (by decide +kernel) (by decide +kernel) base
  · rw [pc, BitVec.add_assoc]; exact chunk_site 40 100 (by decide +kernel) (by decide +kernel) base

attribute [local irreducible] mulOutput probed joined iterate Crypto.Ed25519.FePow.RISCV64.entered

theorem round_sites {base : Addr} {c : Invocation base} {i : Fin 255} {s : CPU}
    (ready : RoundStart c i s) : FetchSites (PowerParcel base) (roundEvents (exponentValue c.cpu) i s) := by
  have w := ready.working
  have sq : ChildSite c true s := ⟨ready.pc, w.stack, w.wrapper, w.child, w.scratch⟩
  have probe := (square_probe ready).2
  have finish := (join_round ready).2.pc
  unfold roundEvents joinedEvents
  apply FetchSites.append
  · apply FetchSites.append
    · exact (mul_args_sites true ready.pc).append (probe_sites sq.out_pc)
    cases take : (exponentValue c.cpu).testBit i.val with
    | false =>
      simp only [take, Bool.false_eq_true, if_false]
      apply FetchSites.map (t := PowerParcel base) (s := ParcelStart instructions base) _ (fun _ h => .inl h)
      apply window_parcels 46
      · have pc : (probed s).pc = base + 116#64 := by
          simpa only [take, Bool.false_eq_true, if_false] using probe.pc
        exact pc
      · unfold inSequence
        decide +kernel
    | true =>
      simp only [take, if_true]
      have pc : (probed s).pc = base + 104#64 := by simpa only [take, if_true] using probe.pc
      apply (mul_args_sites false pc).append
      apply singleton_site
      have child : ChildSite c false (probed s) :=
        ⟨pc, probe.work.stack, probe.work.wrapper, probe.work.child, probe.work.scratch⟩
      rw [child.out_pc]
      exact chunk_site 45 114 (by decide +kernel) (by decide +kernel) base
  · have first : PowerParcel base (joined s).pc := by
      rw [finish]; exact chunk_site 54 132 (by decide +kernel) (by decide +kernel) base
    have second : PowerParcel base ((joined s).pc + 2#64) := by
      rw [finish, BitVec.add_assoc]; exact chunk_site 55 134 (by decide +kernel) (by decide +kernel) base
    exact (singleton_site (tail := []) first).append (singleton_site (tail := []) second)

theorem loop_sites {base : Addr} {c : Invocation base} {s : CPU}
    (start : RoundStart c 254 s) (one : accumulator s = toLE 32 1) (n : Nat) (fit : n ≤ 255) :
    FetchSites (PowerParcel base) (loopEvents (exponentValue c.cpu) s n) := by
  induction n with
  | zero => simp [FetchSites, loopEvents]
  | succ n ih =>
    rw [loopEvents]
    have old := iterate_exact start one n (by omega)
    have more : n < 255 := by omega
    exact (ih (by omega)).append (round_sites
      ⟨by simpa only [more, if_true] using old.pc, old.counter more, old.work⟩)

private theorem power_exit_sites {base : Addr} {c : Invocation base} {s : CPU}
    (work : Working c s) (pc : s.pc = base + 138#64) :
    FetchSites (PowerParcel base) (exitEvents s) := by
  have storePC : (outputStored s).pc = base + 162#64 := by
    rw [(output_effect work).pc, pc, BitVec.add_assoc]
    rfl
  have readyPC : (outputReady s).pc = base + 164#64 := by
    rw [(outputReady_effect s).2.1, storePC, BitVec.add_assoc]
    rfl
  unfold exitEvents
  apply FetchSites.append
  · apply FetchSites.append
    · apply FetchSites.map (t := PowerParcel base) (s := ParcelStart instructions base) _ (fun _ h => .inl h)
      apply window_parcels 56 pc
      unfold inSequence
      decide +kernel
    · apply FetchSites.map (t := PowerParcel base) (s := ParcelStart instructions base) _ (fun _ h => .inl h)
      apply window_parcels 64 storePC
      unfold inSequence
      decide +kernel
  · apply FetchSites.map (t := PowerParcel base) (s := ParcelStart instructions base) _ (fun _ h => .inl h)
    apply window_parcels 65 readyPC
    unfold inSequence
    decide +kernel

private theorem power_entry_sites {base : Addr} {s : CPU} (pc : s.pc = base) :
    FetchSites (PowerParcel base) (observePolyCode powerSetup s) := by
  apply FetchSites.map (t := PowerParcel base) (s := ParcelStart instructions base) _ (fun _ h => .inl h)
  apply window_parcels 0
  · change s.pc = base + 0#64
    rwa [BitVec.add_zero]
  · unfold inSequence
    decide +kernel

private theorem power_sites_n {base : Addr} (c : Invocation base) (n : Nat) (last : n = 255)
    (s : CPU) (initial : Crypto.Ed25519.FePow.RISCV64.entered c.cpu = s)
    (start : RoundStart c 254 s) (one : accumulator s = toLE 32 1) :
    FetchSites (PowerParcel base) (completeEvents c n) := by
  have fit : n ≤ 255 := by omega
  have loop := iterate_exact start one n fit
  have pc := loop.pc.trans (congrArg (base + ·) (if_neg (by omega : ¬ n < 255)))
  rw [completeEvents, initial]
  apply FetchSites.append
  · exact (power_entry_sites c.entry).append (loop_sites start one n fit)
  · exact power_exit_sites loop.work pc

theorem power_sites {base : Addr} (c : Invocation base) :
    FetchSites (PowerParcel base) (completeEvents c 255) := by
  exact @power_sites_n base c 255 rfl (Crypto.Ed25519.FePow.RISCV64.entered c.cpu) rfl (@entry_start base c) (entry_one c.cpu)

end Crypto.Ed25519.Verify.RISCV64
