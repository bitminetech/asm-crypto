import Proofs.BlsKeyCacheFill.RISCVStorePath

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.RISCV64 (Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
theorem grants_append (a b : List Op) (s : CPU) :
    DataGrants (a ++ b) s ↔ DataGrants a s ∧ DataGrants b (execute a s) := by
  induction a generalizing s with
  | nil => simp [DataGrants, execute]
  | cons op tail ih =>
    change ((_ ∧ DataGrants (tail ++ b) (op.step s)) ↔
      (_ ∧ DataGrants tail (op.step s)) ∧ DataGrants b (execute tail (op.step s)))
    rw [ih, and_assoc]

def canRead (s : CPU) (p : Word) := (Access.read p .double).permitted s.mem = true

structure ReadAt (s : CPU) (r : Request) (i : Nat) : Prop where
  stride : canRead s (r.args.cache+8#64)
  offset : canRead s (r.args.cache+16#64)
  status : canRead s (r.slot i).base
  stored : Read s ((r.slot i).base+8#64) 6
  input : Read s (r.input i).base 6

theorem address_grants (s : CPU) (lo : canRead s (s.reg 19#5+8#64)) (hi : canRead s (s.reg 19#5+16#64)) :
    DataGrants addresses s := by
  unfold canRead at lo hi
  simpa (config := {decide := true}) [addresses, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg] using And.intro lo hi

theorem status_grants (s : CPU) (h : canRead s (s.reg 26#5)) : DataGrants statusGate s := by
  unfold canRead at h
  simpa (config := {decide := true}) [statusGate, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg] using h

def scanTrace (s : CPU) :=
  (observations checkEnd s ++ observations locate (tested s)) ++
    if tag (addressed s) = 0#64 then [] else compareTrace (tagged (addressed s))

theorem scan_path (entry s : CPU) (a : Registers r i s) (v : r.Valid) (hi : r.active i)
    (site : s.pc = entry.pc+56#64) (read : Request.read s.mem r.args = r)
    (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s) (access : ReadAt s r i) :
    Scanned entry.pc r i s (scan s) ∧ Replay (imagesAt entry) s (scanTrace s) (scan s) := by
  have q := scan_effect a v hi site read
  obtain ⟨z,m,p,_⟩ := addressed_effect a v (lt_trans hi.2 v.stop_small) hi.2 read
  obtain ⟨h,mem,pc⟩ := test_effect a v (lt_trans hi.2 v.stop_small)
  rw [if_pos hi.2] at pc
  have start : Replay (imagesAt entry) s (observations checkEnd s) (tested s) :=
    fragment_replay (fragments entry).2.2.2.1 site code exec (by rw [bounds_bytes.2.2];exact ⟨rfl,trivial⟩)
  obtain ⟨k,n,gate⟩ := tagged_effect (addressed s)
  have loc : execute locate (tested s) = tagged (addressed s) := by
    simp only [locate_bytes,tagged,addressed,execute,List.foldl_append]
  have grant : DataGrants locate (tested s) := by
    rw [locate_bytes,grants_append]
    refine ⟨address_grants _ ?_ ?_,status_grants _ ?_⟩
    · unfold canRead;rw [h.cache,a.cache,mem];exact access.stride
    · unfold canRead;rw [h.cache,a.cache,mem];exact access.offset
    · change canRead (addressed s) ((addressed s).reg 26#5)
      unfold canRead;rw [z.entry,m];exact access.status
  have path : Replay (imagesAt entry) (tested s) (observations locate (tested s)) (tagged (addressed s)) := by
    rw [←loc]
    exact fragment_replay (fragments entry).2.2.2.2.1 (by rw [pc,site,BitVec.add_assoc];rfl)
      (start.keeps_code code) (start.keeps_exec exec) grant
  have pre := start.append path
  refine ⟨q,?_⟩
  by_cases empty : tag (addressed s) = 0#64
  · rw [scanTrace,if_pos empty,List.append_nil,scan,probe,if_pos empty];exact pre
  · rw [if_neg empty,p,site,BitVec.add_assoc,BitVec.add_assoc] at gate
    rw [scanTrace,if_neg empty,scan,probe,if_neg empty]
    refine pre.append (compare_path entry _ (pre.keeps_code code) (pre.keeps_exec exec) gate ?_ ?_)
    · unfold Read;rw [k.entry,z.entry,n,m];exact access.stored
    · unfold Read;rw [k.key,z.key,n,m];exact access.input

def launchTrace (s : CPU) := observations validateArgs s ++ Child.validate.events (prepare s)

theorem launch_path (entry s : CPU) (site : s.pc = entry.pc+134#64)
    (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s) :
    Replay (imagesAt entry) s (launchTrace s) (launch entry.pc s) := by
  obtain ⟨_,_,pc,_,_⟩ := prepare_effect s
  have callPC : (prepare s).pc = entry.pc + BitVec.ofNat 64 Child.validate.site := by
    rw [pc,site,BitVec.add_assoc];rfl
  have path : Replay (imagesAt entry) s (observations validateArgs s) (prepare s) :=
    fragment_replay (fragments entry).2.2.2.2.2.2.2.2.1 site code exec
      (by rw [validateArgs_bytes];exact ⟨rfl,rfl,trivial⟩)
  exact path.append (Child.validate.replay callPC (path.keeps_code code) (path.keeps_exec exec))

theorem next_path (entry s : CPU) (site : s.pc = entry.pc+214#64)
    (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s) :
    Replay (imagesAt entry) s (observations iterate s) (next s) :=
  fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 site code exec
    (by rw [store_bytes.2.2.2];exact ⟨rfl,rfl,trivial⟩)

end Crypto.BlsKeyCacheFill.RISCV64
