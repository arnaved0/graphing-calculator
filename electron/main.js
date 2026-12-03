const { app, BrowserWindow, Menu, shell } = require('electron');
const path = require('path');
const BRAND = require(path.join(__dirname, '..', 'brand', 'brand.json'));
function createWindow() {
  const win = new BrowserWindow({
    width: 1400, height: 900, minWidth: 700, minHeight: 500, title: BRAND.tabTitle || BRAND.name,
    backgroundColor: '#ffffff', autoHideMenuBar: process.platform !== 'darwin',
    webPreferences: { contextIsolation: true, sandbox: true },
  });
  win.loadFile(path.join(__dirname, '..', 'dist', 'index.html'));
  win.webContents.setWindowOpenHandler(({ url }) => { shell.openExternal(url); return { action: 'deny' }; });
}
const isMac = process.platform === 'darwin';
Menu.setApplicationMenu(Menu.buildFromTemplate([
  ...(isMac ? [{ role: 'appMenu' }] : []),
  { label: 'File', submenu: [
    { label: 'Open Graph…', accelerator: 'CmdOrCtrl+O', click: (_, w) => w && w.webContents.executeJavaScript("document.getElementById('fileIn').click()", true) },
    { label: 'Save Graph', accelerator: 'CmdOrCtrl+S', click: (_, w) => w && w.webContents.sendInputEvent({ type: 'keyDown', keyCode: 's', modifiers: [isMac ? 'meta' : 'control'] }) },
    { type: 'separator' }, isMac ? { role: 'close' } : { role: 'quit' } ] },
  { role: 'editMenu' }, { role: 'viewMenu' }, { role: 'windowMenu' },
]));
app.whenReady().then(() => { createWindow(); app.on('activate', () => { if (!BrowserWindow.getAllWindows().length) createWindow(); }); });
app.on('window-all-closed', () => { if (!isMac) app.quit(); });
