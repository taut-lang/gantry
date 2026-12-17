package sql_test

import (
	"database/sql"
	"testing"
)

func TestSQLNullTypes(t *testing.T) {
	var ns sql.NullString
	if err := ns.Scan("hello"); err != nil {
		t.Fatalf("NullString.Scan: %v", err)
	}
	if !ns.Valid || ns.String != "hello" {
		t.Fatalf("unexpected NullString: %+v", ns)
	}
	if err := ns.Scan(nil); err != nil {
		t.Fatalf("NullString.Scan(nil): %v", err)
	}
	if ns.Valid {
		t.Fatal("expected invalid after nil scan")
	}

	var ni sql.NullInt64
	if err := ni.Scan(int64(99)); err != nil {
		t.Fatalf("NullInt64.Scan: %v", err)
	}
	if !ni.Valid || ni.Int64 != 99 {
		t.Fatalf("unexpected NullInt64: %+v", ni)
	}

	var nb sql.NullBool
	if err := nb.Scan(true); err != nil || !nb.Valid || !nb.Bool {
		t.Fatalf("unexpected NullBool: %+v err=%v", nb, err)
	}
}
