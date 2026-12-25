}
        print(f"✅ Telegram'a {len(to_send)} maç gönderildi.")
    else:
        print(f"ℹ️ Gönderilecek yeni alarm yok (toplam aday: {len(alert_all)}, min MS {tol_lbl}: %{MS_MIN_PCT:.1f}).")

    show_lig = bool(GITHUB_LIG_ESLE or any(x.get("Lig") for x in liste))
    readme_md = build_readme_markdown(
        now_tr=now_tr,
        kaynak_adi=kaynak_adi,
        meta=meta,
        archive_len=len(kapanis_pool),
        total_events=len(events),
        liste=liste,
        alert_all=alert_all,
        tol_lbl=tol_lbl,
        ms_col=ms_col,
        au_col=au_col,
        show_lig=show_lig,
        sent_count_new=len(to_send),
    )
    with open(README_FILE, "w", encoding="utf-8") as f:
        f.write(readme_md)
    print(f"📝 {README_FILE} güncellendi ({len(liste)} satır).")

    pages_html = build_pages_html(
        now_tr=now_tr,
        kaynak_adi=kaynak_adi,
        meta=meta,
        archive_len=len(kapanis_pool),
        total_events=len(events),
        liste=liste,
        alert_all=alert_all,
        tol_lbl=tol_lbl,
        ms_col=ms_col,
        au_col=au_col,
        sent_count_new=len(to_send),
    )
    pages_dir = os.path.dirname(PAGES_FILE)
    if pages_dir:
        os.makedirs(pages_dir, exist_ok=True)
    with open(PAGES_FILE, "w", encoding="utf-8") as f:
        f.write(pages_html)
    print(f"🌐 {PAGES_FILE} güncellendi ({len(liste)} satır).")

    state["last_run"] = now_str
    save_scan_log(liste, now_tr, tol_pct, ms_col, au_col)
    save_state(state)


if __name__ == "__main__":
    main()
